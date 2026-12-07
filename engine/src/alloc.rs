//! mimalloc (what Canonical runs on), counting the live bytes so the search
//! can stop at a memory bound. The search is asked to stop at the bound; one
//! step of it can still allocate without end (a term that unfolds into a
//! huge one), so past a hard cap the process ends there and then, with the
//! same last line.

use mimalloc::MiMalloc;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct Counting;

static ALLOCATED: AtomicUsize = AtomicUsize::new(0);
static CAP: AtomicUsize = AtomicUsize::new(usize::MAX);

const LAST: &[u8] = b"{\"done\":\"memory\",\"steps\":0,\"found\":0}\n";

#[inline]
fn grow(size: usize) {
    if ALLOCATED.fetch_add(size, Ordering::Relaxed) + size > CAP.load(Ordering::Relaxed) {
        // no allocation from here on: a raw write, then out
        unsafe {
            libc::write(1, LAST.as_ptr() as *const libc::c_void, LAST.len());
            libc::_exit(0);
        }
    }
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = MiMalloc.alloc(layout);
        if !p.is_null() {
            grow(layout.size());
        }
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = MiMalloc.alloc_zeroed(layout);
        if !p.is_null() {
            grow(layout.size());
        }
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        MiMalloc.dealloc(ptr, layout);
        ALLOCATED.fetch_sub(layout.size(), Ordering::Relaxed);
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let p = MiMalloc.realloc(ptr, layout, new_size);
        if !p.is_null() {
            ALLOCATED.fetch_sub(layout.size(), Ordering::Relaxed);
            grow(new_size);
        }
        p
    }
}

pub fn allocated() -> usize {
    ALLOCATED.load(Ordering::Relaxed)
}

/// The hard cap, in bytes: live memory past it ends the process.
pub fn cap(bytes: usize) {
    CAP.store(bytes, Ordering::Relaxed);
}
