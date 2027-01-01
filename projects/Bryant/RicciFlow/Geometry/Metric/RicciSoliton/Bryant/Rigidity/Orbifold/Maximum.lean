/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum

/-! # Drift maximum principle on compact orbifold sublevels -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- At an interior maximum of the perturbed function, the full chart lift also has a
local maximum. The boundary of a centered uniformizing ball does not enter the argument. -/
theorem le_of_weightedLaplacian_nonneg_on_sublevel (g : RiemannianMetric A)
    (f : SmoothFunction A) (v : X → ℝ)
    (Vf : ∀ y, C^∞⟮model, (A.chart y).Domain; ℝ⟯)
    (hV : ∀ y z, Vf y z = v ((A.chart y).project z))
    {a K : ℝ} (hc : IsCompact {x : X | f x ≤ a})
    (hf : ∀ y, f y < a → 0 < weightedLaplacian (g.lift y) (-(f.lift y))
      (f.lift y) (A.chart y).origin)
    (hv : ∀ y, f y < a → 0 ≤ weightedLaplacian (g.lift y) (-(f.lift y))
      (Vf y) (A.chart y).origin)
    (hb : ∀ y, f y = a → v y ≤ K) (x : X) (hx : f x ≤ a) : v x ≤ K := by
  have hcont : Continuous v := A.continuous_of_charts _ fun p =>
    ((Vf p).contMDiff.continuous).congr (hV p)
  have hε (ε : ℝ) (hε : 0 < ε) : v x + ε * f x ≤ K + ε * a := by
    let G y := v y + ε * f y
    let S := {y : X | f y ≤ a}
    obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨x, hx⟩)
      (show Continuous G from hcont.add (continuous_const.mul f.continuous)).continuousOn
    have hfy : f y = a := by
      by_contra hne
      have hlt := lt_of_le_of_ne (show f y ≤ a from hy) hne
      have hnb : S ∈ 𝓝 y := (f.continuous.continuousAt.eventually_lt_const hlt).mono
        (fun z hz => hz.le)
      have hloc : ∀ᶠ z in 𝓝 y, G z ≤ G y := hmax.isLocalMax hnb
      let w := Vf y + ε • f.lift y
      have hw (z : (A.chart y).Domain) : w z = G ((A.chart y).project z) := by
        change Vf y z + ε * f ((A.chart y).project z) = _
        rw [hV]
      have hwmax : IsLocalMax (w : (A.chart y).Domain → ℝ) (A.chart y).origin := by
        have hh := ((A.chart y).eventually_project_iff (A.chart y).origin
          (fun z => G z ≤ G y)).mp (by simpa only [A.center] using hloc)
        filter_upwards [hh] with z hz
        simpa only [hw, A.center] using hz
      have hle := weightedLaplacian_nonpos_of_localMax (g.lift y) (-(f.lift y)) w hwmax
      rw [show w = Vf y + ε • f.lift y from rfl, weightedLaplacian_add,
        weightedLaplacian_const_smul] at hle
      exact (add_pos_of_nonneg_of_pos (hv y hlt) (mul_pos hε (hf y hlt))).not_ge hle
    have hxy : G x ≤ G y := hmax hx
    change v x + ε * f x ≤ v y + ε * f y at hxy
    rw [hfy] at hxy
    exact hxy.trans (add_le_add_left (hb y hfy) _)
  by_contra! h
  let ε := (v x - K) / (a - f x + 1)
  have hd : 0 < a - f x + 1 := by linarith
  have hεpos : 0 < ε := div_pos (sub_pos.mpr h) hd
  have he := hε ε hεpos
  have hid : ε * (a - f x + 1) = v x - K := div_mul_cancel₀ _ hd.ne'
  linarith

end BryantOrbifold
