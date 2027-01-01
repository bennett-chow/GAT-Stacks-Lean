module

public import DifferentialGeometry.Analysis.TimeInterval.Defs

/-!
# Genuine time intervals

DG's `RealTimeInterval` records a carrier set of times and an open set of regular times, each
regular time having the carrier as a neighbourhood. Neither set needs to be an interval: the carrier
`{0, 1}` with no regular time is a `RealTimeInterval`. Statements that quote the analysis of Ricci
flows on a time interval `I ⊂ ℝ` (Bamler, arXiv:2008.07093v3, §2.2: "it will be understood that
`I ⊂ ℝ` is an interval, called the time-interval"; the manuscript's flows on `[0, T)`) need the
carrier to be an interval with nonempty interior whose regular times are exactly its interior
points. This file records that predicate and proves it for DG's named intervals.
-/

@[expose] public section

namespace DifferentialGeometry.Geometry.Curvature.RealTimeInterval

open Set

/-- `D` is a genuine time interval: its carrier is an interval (order-connected) with nonempty
interior, and its regular times are exactly the interior points of the carrier. -/
structure IsGenuine (D : RealTimeInterval) : Prop where
  ordConnected : D.carrier.OrdConnected
  regular_eq : D.regular = interior D.carrier
  interior_nonempty : (interior D.carrier).Nonempty

/-- `[a, b]` with `a < b` is a genuine time interval. -/
theorem closed_isGenuine {a b : ℝ} (hab : a < b) : (closed a b hab.le).IsGenuine where
  ordConnected := ordConnected_Icc
  regular_eq := by simp [closed, interior_Icc]
  interior_nonempty := by simpa [closed, interior_Icc] using nonempty_Ioo.2 hab

/-- `[a, b)` with `a < b` is a genuine time interval. -/
theorem closedOpen_isGenuine {a b : ℝ} (hab : a < b) : (closedOpen a b hab).IsGenuine where
  ordConnected := ordConnected_Ico
  regular_eq := by simp [closedOpen, interior_Ico]
  interior_nonempty := by simpa [closedOpen, interior_Ico] using nonempty_Ioo.2 hab

end DifferentialGeometry.Geometry.Curvature.RealTimeInterval
