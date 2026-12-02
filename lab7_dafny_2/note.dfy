method Sqrt(a: real) returns (x: real)
    decreases *  // disables termination check
    ensures x * x == a
{
    x := *;  // ‘indefinite’ assignment
    while x * x != a
        decreases *  // disables termination check
    {
        // do nothing!
    }
}

function interleave(a: seq<int>, b: seq<int>): seq<int>
{
    if a == [] then
      b
    else
      [a[0]] + interleave(b, a[1..])
}

/*
interleave([1, 2], [7, 8])
= [1] + interleave([7, 8], [2])
= [1] + [7] + interleave([2], [8])
= [1] + [7] + [2] + interleave([8], [])
= [1] + [7] + [2] + [8] + interleave([], [])
= [1] + [7] + [2] + [8] + []
= [1, 7, 2, 8]
*/

