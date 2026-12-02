// These postconditions are not sufficient to fully specify a filter method.
// Although every output element satisfies P and comes from the input array,
// they do not guarantee that all elements satisfying P are included.
//
// For example, if a = [1, 2, 4, 6] and P checks for even numbers,
// returning [2] would satisfy all three postconditions,
// even though the expected output is [2, 4, 6].
//
// Additionally, the multiset condition does not guarantee that the
// original order or all matching duplicate occurrences are preserved.
//
// Therefore, stronger postconditions are needed to ensure that every
// element satisfying P is included exactly as often as it appears
// in the input array, while preserving the original order.

method Filter<T>(a: array<T>, P: T -> bool)
    returns (s: seq<T>)
    ensures forall k :: 0 <= k < |s| ==> P(s[k])
    ensures |s| == 0 ==>
        (forall k :: 0 <= k < a.Length ==> !P(a[k]))
    ensures multiset(s) <= multiset(a[..])
{
    s := [];
    var index := 0;
    while index < a.Length
        invariant 0 <= index <= a.Length
        invariant forall k :: 0 <= k < |s| ==> P(s[k])
        invariant |s| == 0 ==>
            (forall k :: 0 <= k < index ==> !P(a[k]))
        invariant multiset(s) <= multiset(a[..index])
    {
        if P(a[index]) {
            s := s + [a[index]];
        }
        index := index + 1;
    }
    assert index == a.Length;
    assert a[..index] == a[..];
    assert multiset(s) <= multiset(a[..]);
}