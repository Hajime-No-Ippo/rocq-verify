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