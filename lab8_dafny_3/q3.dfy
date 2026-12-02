method Smallest(a: array<int>) returns (minIndex: nat)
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