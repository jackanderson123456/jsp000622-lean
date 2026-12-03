import Mathlib.Tactic.Sat.FromLRAT

namespace SmallCover

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
lrat_proof eight_refutation
  (include_str "eight.cnf")
  (include_str "eight.lrat")

end SmallCover
