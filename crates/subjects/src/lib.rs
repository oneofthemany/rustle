//! Ordinary Rust functions whose compiled bytes Rustle verifies.
//! Their specs are in `crates/rustle/src/specs.rs`.
#![no_std]
// Rust passes a slice as a pointer and a length, which C has no type for.
#![allow(improper_ctypes_definitions)]

#[unsafe(no_mangle)]
pub extern "C" fn max_i32(a: i32, b: i32) -> i32 {
    if a > b { a } else { b }
}

#[unsafe(no_mangle)]
pub extern "C" fn max_u64(a: u64, b: u64) -> u64 {
    if a > b { a } else { b }
}

#[unsafe(no_mangle)]
pub extern "C" fn sat_add_u32(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn sat_add_u64(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn sat_add_i32(a: i32, b: i32) -> i32 {
    a.saturating_add(b)
}

/// Branchless absolute value. Wraps, so `i32::MIN` maps to itself.
#[unsafe(no_mangle)]
pub extern "C" fn abs_i32(a: i32) -> i32 {
    let mask = a >> 31;
    (a ^ mask).wrapping_sub(mask)
}

/// Branchless absolute value. Wraps, so `i64::MIN` maps to itself.
#[unsafe(no_mangle)]
pub extern "C" fn abs_i64(a: i64) -> i64 {
    let mask = a >> 63;
    (a ^ mask).wrapping_sub(mask)
}

/// Sorts an array of three. Without optimization the array is on the stack.
#[unsafe(no_mangle)]
pub extern "C" fn median_i32(a: i32, b: i32, c: i32) -> i32 {
    let mut v = [a, b, c];
    if v[0] > v[1] {
        v = [v[1], v[0], v[2]];
    }
    if v[1] > v[2] {
        v = [v[0], v[2], v[1]];
    }
    if v[0] > v[1] {
        v = [v[1], v[0], v[2]];
    }
    v[1]
}

/// Swaps the two halves of `a` through an array that is in memory at any optimization level.
#[unsafe(no_mangle)]
pub extern "C" fn swap_halves(a: u64) -> u64 {
    let mut v = [a as u32, (a >> 32) as u32];
    // SAFETY: the assembly is only a comment. The compiler has to assume that it uses `v`.
    unsafe { core::arch::asm!("/* {0} */", in(reg) &raw mut v) };
    (v[0] as u64) << 32 | v[1] as u64
}

/// `v[i]`, or `default` if `i` is out of bounds.
#[unsafe(no_mangle)]
pub extern "C" fn get_or(v: &[u32], i: usize, default: u32) -> u32 {
    if i < v.len() { v[i] } else { default }
}

/// Swaps two values through pointers.
#[unsafe(no_mangle)]
pub extern "C" fn swap_refs(a: &mut u64, b: &mut u64) {
    let old = *a;
    *a = *b;
    *b = old;
}

/// Swaps two elements, which may be the same one. Returns 1, or 0 if either is out of bounds.
#[unsafe(no_mangle)]
pub extern "C" fn swap_at(v: &mut [u32], i: usize, j: usize) -> u32 {
    if i < v.len() && j < v.len() {
        let old = v[i];
        v[i] = v[j];
        v[j] = old;
        1
    } else {
        0
    }
}

/// The sum of all elements, which wraps.
#[unsafe(no_mangle)]
pub extern "C" fn sum(v: &[u32]) -> u32 {
    let (mut total, mut i) = (0u32, 0);
    while i < v.len() {
        total = total.wrapping_add(v[i]);
        i += 1;
    }
    total
}

/// A hash of the bytes in order.
#[unsafe(no_mangle)]
pub extern "C" fn hash(v: &[u8]) -> u64 {
    let (mut h, mut i) = (0xcbf2_9ce4_8422_2325, 0);
    while i < v.len() {
        h = (h << 5 | h >> 59) ^ v[i] as u64;
        i += 1;
    }
    h
}

/// Where `x` first occurs, or the length if it doesn't.
#[unsafe(no_mangle)]
pub extern "C" fn position(v: &[u32], x: u32) -> usize {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return i;
        }
        i += 1;
    }
    i
}

/// Adds `x` to each element, which wraps.
#[unsafe(no_mangle)]
pub extern "C" fn add_to_all(v: &mut [u32], x: u32) {
    let mut i = 0;
    while i < v.len() {
        v[i] = v[i].wrapping_add(x);
        i += 1;
    }
}

/// The largest of three, by calling the standard library.
#[unsafe(no_mangle)]
pub extern "C" fn max_of_three(a: i32, b: i32, c: i32) -> i32 {
    a.max(b).max(c)
}

/// `sum`, with a `for` loop over the slice.
#[unsafe(no_mangle)]
pub extern "C" fn sum_for(v: &[u32]) -> u32 {
    let mut total = 0u32;
    for x in v {
        total = total.wrapping_add(*x);
    }
    total
}

/// `sum`, with an iterator and a closure.
#[unsafe(no_mangle)]
pub extern "C" fn sum_fold(v: &[u32]) -> u32 {
    v.iter().fold(0, |total, x| total.wrapping_add(*x))
}

/// `hash`, with a `for` loop over a range.
#[unsafe(no_mangle)]
pub extern "C" fn hash_range(v: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for i in 0..v.len() {
        h = h.rotate_left(5) ^ v[i] as u64;
    }
    h
}

/// A hash that also depends on where each element is.
#[unsafe(no_mangle)]
pub extern "C" fn hash_enumerate(v: &[u32]) -> u64 {
    let mut h = 0u64;
    for (i, x) in v.iter().enumerate() {
        h = h.rotate_left(7) ^ (*x as u64).wrapping_add(i as u64);
    }
    h
}

/// `position`, from the standard library.
#[unsafe(no_mangle)]
pub extern "C" fn position_iter(v: &[u32], x: u32) -> usize {
    v.iter().position(|y| *y == x).unwrap_or(v.len())
}

/// `add_to_all`, with an iterator that lends each element.
#[unsafe(no_mangle)]
pub extern "C" fn add_iter_mut(v: &mut [u32], x: u32) {
    for y in v.iter_mut() {
        *y = y.wrapping_add(x);
    }
}

#[inline(never)]
fn mix(h: u64, x: u32) -> u64 {
    (h ^ x as u64).wrapping_mul(0x0100_0000_01b3)
}

/// The FNV-1a hash, one element at a time, through a call that is there at any optimization level.
#[unsafe(no_mangle)]
pub extern "C" fn hash_calls(v: &[u32]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325;
    for x in v {
        h = mix(h, *x);
    }
    h
}

/// How many elements of a sorted slice are less than `x`.
#[unsafe(no_mangle)]
pub extern "C" fn lower_bound(v: &[u32], x: u32) -> usize {
    let (mut lo, mut hi) = (0, v.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// `lower_bound`, from the standard library.
#[unsafe(no_mangle)]
pub extern "C" fn partition_point(v: &[u32], x: u32) -> usize {
    v.partition_point(|y| *y < x)
}

/// Somewhere that `x` is in a sorted slice, or the length if it isn't, from the standard library.
#[unsafe(no_mangle)]
pub extern "C" fn binary_search(v: &[u32], x: u32) -> usize {
    v.binary_search(&x).unwrap_or(v.len())
}

/// Sorts by swapping each element down to its place.
#[unsafe(no_mangle)]
pub extern "C" fn insertion_sort(v: &mut [u32]) {
    for i in 1..v.len() {
        let mut j = i;
        while j > 0 && v[j - 1] > v[j] {
            v.swap(j - 1, j);
            j -= 1;
        }
    }
}

/// Sorts by moving larger elements up, which overwrites one until the end.
#[unsafe(no_mangle)]
pub extern "C" fn insertion_sort_shift(v: &mut [u32]) {
    for i in 1..v.len() {
        let x = v[i];
        let mut j = i;
        while j > 0 && v[j - 1] > x {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
    }
}

/// Sorts by finding the least of what is left.
#[unsafe(no_mangle)]
pub extern "C" fn selection_sort(v: &mut [u32]) {
    for i in 0..v.len() {
        let mut least = i;
        for j in i + 1..v.len() {
            if v[j] < v[least] {
                least = j;
            }
        }
        v.swap(i, least);
    }
}

/// Moves the element at `node` down, past its larger child, until the elements before `end`
/// that are below `node` form a heap again.
fn sift_down(v: &mut [u32], mut node: usize, end: usize) {
    loop {
        let mut child = 2 * node + 1;
        if child >= end {
            break;
        }
        if child + 1 < end && v[child] < v[child + 1] {
            child += 1;
        }
        if v[node] >= v[child] {
            break;
        }
        v.swap(node, child);
        node = child;
    }
}

/// Sorts by making a heap, then moving its largest element to the end, again and again.
#[unsafe(no_mangle)]
pub extern "C" fn heapsort(v: &mut [u32]) {
    let len = v.len();
    for i in (0..len / 2).rev() {
        sift_down(v, i, len);
    }
    for end in (1..len).rev() {
        v.swap(0, end);
        sift_down(v, 0, end);
    }
}

/// Moves the middle element to where it belongs, with the smaller ones before it and the others
/// after it, and says where that is.
fn partition(v: &mut [u32]) -> usize {
    let last = v.len() - 1;
    v.swap(v.len() / 2, last);
    let pivot = v[last];
    let mut store = 0;
    for i in 0..last {
        if v[i] < pivot {
            v.swap(i, store);
            store += 1;
        }
    }
    v.swap(store, last);
    store
}

/// Sorts by splitting around the middle element. It calls itself for the shorter part and goes
/// round again for the longer one, so that it is never more than about 64 calls deep.
#[unsafe(no_mangle)]
pub extern "C" fn quicksort(mut v: &mut [u32]) {
    while v.len() > 1 {
        let middle = partition(v);
        let (left, right) = core::mem::take(&mut v).split_at_mut(middle);
        let right = &mut right[1..];
        if left.len() < right.len() {
            quicksort(left);
            v = right;
        } else {
            quicksort(right);
            v = left;
        }
    }
}

/// Sorts by moving the greatest of what is left to the end.
#[unsafe(no_mangle)]
pub extern "C" fn bubble_sort(v: &mut [u32]) {
    let mut end = v.len();
    while end > 1 {
        for i in 1..end {
            if v[i - 1] > v[i] {
                v.swap(i - 1, i);
            }
        }
        end -= 1;
    }
}
