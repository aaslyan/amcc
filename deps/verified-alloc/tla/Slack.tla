-------------------------------- MODULE Slack --------------------------------
(* Heap.slack_le, n + n / 2^slBits + 2 al + 5 overhead, against the model's  *)
(* slack (Fit.lean) for slBits = 5 (the C) and for the small configurations' *)
(* slBits = 2.  Run: tlc Slack.tla -config Slack.cfg; the ASSUMEs print.     *)
EXTENDS Naturals, TLC

Adjust(n)  == LET r == ((n + 7) \div 8) * 8 IN IF r < 16 THEN 16 ELSE r
Need(n, al) == IF al <= 8 THEN Adjust(n) ELSE Adjust(n) + al + 24
Slack(sll, n, al) == Need(n, al) + Need(n, al) \div 2^sll + 46
Bound(sll, n, al) == n + n \div 2^sll + 2 * al + 5 * 16
Bad(sll, top) == {<<n, al>> \in (1..top) \X {2^k : k \in 0..12} :
                    n + al <= top /\ Slack(sll, n, al) > Bound(sll, n, al)}

ASSUME PrintT(<<"slBits = 5, n + al <= 8192, counterexamples:", Bad(5, 8192)>>)
ASSUME PrintT(<<"slBits = 2, n + al <= 256, counterexamples:", Bad(2, 256)>>)
ASSUME Bad(5, 8192) = {}

VARIABLE x
Init == x = 0
Next == UNCHANGED x
=============================================================================
