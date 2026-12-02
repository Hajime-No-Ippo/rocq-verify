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