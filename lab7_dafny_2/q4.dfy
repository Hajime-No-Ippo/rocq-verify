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