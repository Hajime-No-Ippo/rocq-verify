function MaxDef(a: int, b: int): int
{
    if a > b then a else b
}
method Max(a: int, b: int) returns (m: int)
    ensures m == MaxDef(a, b)
{
    // todo
    if a < b {
        m := b;
    } else {
        m := a;
    }
}
method {:test} TestMax()
{
    var x := Max(2, 3);
    assert x == 3;

    var y := Max(-4, 1);
    assert y == 1;

    var z := Max(0, 0);
    assert z == 0;
}



function MinDef(a: int, b: int): int
{
    if a < b then a else b
}
method Min(a: int, b: int) returns (m: int)
    ensures m == MinDef(a, b)
{
    // todo
    if a < b {
        m := a;
    } else {
        m := b;
    }
}
method {:test} TestMin()
{
    var x := Min(2, 3);
    assert x == 2;

    var y := Min(-4, 1);
    assert y == -4;

    var z := Min(0, 0);
    assert z == 0;
}

function pow2(n: nat): nat
{
    if n == 0 then
        // todo
        1
    else
        // todo
        2 * pow2(n - 1)
}

function pow(a: int, n: nat): int
{
    if n == 0 then
        // todo
        1
    else
        // todo
        a * pow(a, n - 1)
}
method Pow(a: int, n: nat) returns (result: int)
    // needs postcondition
    ensures pow(a, n) == result
{
    // todo
    var i := 0;
    result := 1;
    while i < n
        invariant 0 <= i <= n
        invariant result == pow(a, i)
        // needs another invariant
    {
        // todo
        result := result * a;
        i := i + 1;
    }
}


function gcd(a: int, b: int): int
    requires a > 0 && b > 0
    decreases a + b
{
    if a == b then
      a
    else if b > a then
      gcd(b - a, a)
    else
      gcd(b, a - b)
}

method Gcd(a: int, b: int) returns (x: int)
    requires a > 0 && b > 0
    ensures x == gcd(a, b)
{
    var p := a;
    var q := b;
    while p != q
        invariant p > 0 && q > 0
        invariant gcd(p, q) == gcd(a, b)
        decreases p + q
    {
        if q > p {
          p, q := q - p, p;
        }else{
          p, q := q, p - q;
        }
    }
    x := p;
}

predicate sorted(a: array<int>)
    reads a
{
    forall i, j | 0 <= i < j < a.Length :: a[i] <= a[j]   
}

method BinarySearch(a: array<int>, value: int) returns (index: int)
    requires sorted(a)
    ensures index == -1 || 0 <= index < a.Length
    ensures index == -1 ==> value !in a[..]
    ensures index >= 0  ==> a[index] == value
{
    var low := 0;
    var high := a.Length;

    while low < high
        invariant 0 <= low <= high <= a.Length
        invariant value !in a[..low] && value !in a[high..]
    {
        var mid := (high + low) / 2;

        if a[mid] < value {
            low := mid + 1;
        } else if a[mid] > value {
            high := mid;
        } else {
            return mid;
        }
    }
    index := -1;
}


