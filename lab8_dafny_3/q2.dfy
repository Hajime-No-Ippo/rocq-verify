function Fib(n: nat): nat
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

}