import Plan
namespace SmoothTransfer
open Plan

-- The first positive threshold gives one edge, then its reverse.
example : check 1 6 (cut 6 done (put 6 3 (cut 6 done (put 3 6 done)))) 1 0 0 0 0 = true := by
  decide +kernel

-- A repeated left endpoint does not pay for a second omission.
example : check 1 6 (cut 12 done (put 6 3 (cut 12 done (put 6 12 done)))) 1 0 0 0 0 = false := by
  decide +kernel

-- Deleting the second edge leaves one prefix short.
example : check 1 6 (cut 6 done (put 6 3 (cut 6 done done))) 1 0 0 0 0 = false := by
  decide +kernel
end SmoothTransfer
