method SumFirst(n: nat) returns (sum: nat)
    ensures sum == n * (n + 1) / 2
{
    // todo
    sum := 0;
    var i := 0;
    while i < n
        invariant 0 <= i <= n
        invariant sum == i * (i + 1) / 2
    {
        i := i + 1;
        sum := sum + i;
    }
}function Fib(n: nat): nat
{
    if n < 2 then n else Fib(n - 1) + Fib(n - 2)
}
method FibIter(n: nat) returns (x: nat)
    ensures x == Fib(n)
{
    // todo
    var i := 0;
    var y := 1;
    x := 0;
    while i < n
        invariant 0 <= i <= n
        invariant x == Fib(i)
        invariant y == Fib(i + 1)
    {
        x, y := y, x + y;
        i := i + 1;
    }

}method Smallest(a: array<int>) returns (minIndex: nat)
    requires a.Length > 0
    ensures 0 <= minIndex < a.Length
    ensures forall k :: 0 <= k < a.Length ==> a[k] >= a[minIndex]
{
    // todo
    minIndex := 0;
    var index := 0;
    var n := a.Length;    
    var min := a[0];

    while index < n
        invariant 0 <= index <= a.Length
        invariant 0 <= minIndex < a.Length
        invariant min == a[minIndex]
        invariant forall k :: 0 <= k < index ==> a[k] >= min
    {
        var cur := a[index];

        if cur < min {
            min := cur;
            minIndex := index;
        } else {
            min := min;
        }
        index := index + 1;
    }
}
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