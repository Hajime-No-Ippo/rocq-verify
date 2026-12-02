function AbsDef(x: int): int
{
    if x < 0 then -x else x
}

method Abs(x: int) returns (result: int)
{
    if x < 0 {
        result := -x;
    } else {
        result := x;
    }
}

method {:main} Main () 
{
    var x := AbsDef(-3);
    assert x > 0;
    var y := Abs(-3);
    assert y > 0;
}