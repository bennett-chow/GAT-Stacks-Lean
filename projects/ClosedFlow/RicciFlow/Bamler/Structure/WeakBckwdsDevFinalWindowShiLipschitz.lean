/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiRmDeriv
import RicciFlow.Geometry.Flow.RicciFlow.LocalInteriorShi

/-! # Child 4b-S proved: Shi's estimate makes `|Rm|` Lipschitz in time

Shi, J. Differential Geom. 30 (1989); Chow–Lu–Ni, Theorem 14.16.

`closedRowShiTimeLipschitz : ClosedRowShiTimeLipschitzStatement E`
(`WeakBckwdsDevFinalWindowShiChildren.lean`). At each `s ∈ [T - τ/2, T]` the local interior
Shi estimate (`localInteriorShi`) on `[s - τ/2, s]`, with the time-`(s - τ/2)` ball of radius
`ρ`, bounds `|∇²Rm|(p, s) ≤ A₂(n, K, ρ, τ)`. The two-sided derivative bound
`finalWindowShi_rmNormSq_hasDerivAt_abs_le` then gives `|∂ₛ|Rm|²| ≤ A |Rm|` with
`A = c(n) K² + 2 n³ A₂`, and `finalWindowShi_sqrt_le_of_hasDerivAt` turns this into the
Lipschitz bound `|Rm|(p, s) ≤ |Rm|(p, s') + (A/2)|s - s'|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow.LocalInteriorShi
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## A square root with a derivative bound is Lipschitz -/

/-- **`√f` is Lipschitz when `|f'| ≤ A √f`.** If `f ≥ 0` on `[a, b]` and at each point of
`[a, b]` `f` has a derivative `d` with `|d| ≤ A √f`, then `√f(s) ≤ √f(s') + (A/2)|s - s'|` on
`[a, b]`. Proof: `√(f + ε)` has derivative of size `≤ A/2` (mean value inequality), and
`√(f + ε) ≤ √f + √ε`; let `ε → 0`. -/
theorem finalWindowShi_sqrt_le_of_hasDerivAt {f : ℝ → ℝ} {a b A : ℝ} (hA : 0 ≤ A)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hd : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ A * Real.sqrt (f t)) :
    ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      Real.sqrt (f s) ≤ Real.sqrt (f s') + A / 2 * |s - s'| := by
  choose! d hd1 hd2 using hd
  intro s hs s' hs'
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ ^ 2 with hε
  have hεpos : 0 < ε := by positivity
  have hpos : ∀ t ∈ Icc a b, 0 < f t + ε := fun t ht => by linarith [hf0 t ht]
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => Real.sqrt (f r + ε))
      (d t / (2 * Real.sqrt (f t + ε))) (Icc a b) t := by
    intro t ht
    exact (((hd1 t ht).add_const ε).sqrt (hpos t ht).ne').hasDerivWithinAt
  have hbd : ∀ t ∈ Icc a b, ‖d t / (2 * Real.sqrt (f t + ε))‖ ≤ A / 2 := by
    intro t ht
    have hsq : 0 < Real.sqrt (f t + ε) := Real.sqrt_pos.2 (hpos t ht)
    have hle : Real.sqrt (f t) ≤ Real.sqrt (f t + ε) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * _),
      div_le_iff₀ (by positivity)]
    calc |d t| ≤ A * Real.sqrt (f t) := hd2 t ht
      _ ≤ A * Real.sqrt (f t + ε) := mul_le_mul_of_nonneg_left hle hA
      _ = A / 2 * (2 * Real.sqrt (f t + ε)) := by ring
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hs' hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have h1 : Real.sqrt (f s) ≤ Real.sqrt (f s + ε) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (f s' + ε) ≤ Real.sqrt (f s') + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (hf0 s' hs')
    nlinarith [Real.sqrt_nonneg (f s')]
  have h3 := (abs_le.1 hmv).2
  linarith

/-! ## Child 4b-S -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|Rm|` of a row is the square root of the level-zero tower norm. -/
theorem finalWindowShi_rmNorm_eq (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (q : X.data.M) :
    weakBckwdsDevRmNorm X s q =
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 0 s q) := rfl

/-- **Child 4b-S, proved.** See the module docstring. -/
theorem closedRowShiTimeLipschitz : ClosedRowShiTimeLipschitzStatement.{u} E := by
  intro hE τ ρ K hτ hρ hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set A₂ := localInteriorShiConst (Module.finrank ℝ E) 2 K ρ (τ / 2) with hA₂
  have hA₂0 : 0 ≤ A₂ := localInteriorShiConst_nonneg _ _ hK.le
  set c := rmTowerCost (Module.finrank ℝ E) 0 with hc
  have hc0 : 0 ≤ c := rmTowerCost_nonneg _ _
  set N := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (4 + 2)) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set A := c * K ^ 2 + 2 * (N * A₂) with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A / 2, by positivity, ?_⟩
  intro X T hreg p hball s hs s' hs'
  -- a regular neighbourhood of `[T - τ, T]`
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 X.domain.regular_isOpen (T - τ)
    (hreg ⟨le_rfl, by linarith⟩)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 X.domain.regular_isOpen T
    (hreg ⟨by linarith, le_rfl⟩)
  set e := min δ₁ δ₂ / 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e < δ₁ := by have := min_le_left δ₁ δ₂; linarith
  have he2 : e < δ₂ := by have := min_le_right δ₁ δ₂; linarith
  have hIcc : Icc (T - τ - e) (T + e) ⊆ X.domain.regular := by
    intro r hr
    rcases lt_or_ge r (T - τ) with h1 | h1
    · exact hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1])
    rcases le_or_gt r T with h2 | h2
    · exact hreg ⟨h1, h2⟩
    · exact hb₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
  have hslab : Icc (T - τ - e) (T + e) ⊆ X.domain.carrier :=
    hIcc.trans X.domain.regular_subset
  have hcn : ∀ (r : ℝ) (q : X.data.M), weakBckwdsDevRmNorm X r q =
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric r) q := by
    intro r q
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  -- `|Rm|(p) ≤ K` on the window
  have hK0 : ∀ r ∈ Icc (T - τ) T, weakBckwdsDevRmNorm X r p ≤ K := by
    intro r hr
    refine hball r hr p ?_ r hr
    rw [riemannianEDistOf_self]
    exact zero_le
  -- Shi: `|∇²Rm|(p, r) ≤ A₂` on `[T - τ/2, T]`
  have hshi : ∀ r ∈ Icc (T - τ / 2) T,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 2 r p) ≤ A₂ := by
    intro r hr
    refine localInteriorShi 𝓘(ℝ, E) X.data.M X.data.S X.data.isSolution
      (a := T - τ - e) (b := T + e) (t₀ := r) (T := τ / 2) hK hρ (by positivity)
      (by linarith [hr.1]) (by linarith [hr.2]) hslab
      (fun q hq => hIcc (Ioo_subset_Icc_self hq)) p ?_ ?_ 2 r
      ⟨by linarith, le_rfl⟩ p ?_
    · exact (isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).isCompact
    · intro r' hr' q hq
      rw [← hcn]
      exact hball (r - τ / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩ q hq r'
        ⟨by linarith [hr.1, hr'.1], by linarith [hr.2, hr'.2]⟩
    · rw [riemannianEDistOf_self]
      exact zero_le
  -- the derivative bound and the Lipschitz conclusion
  have hlip := finalWindowShi_sqrt_le_of_hasDerivAt (a := T - τ / 2) (b := T)
    (f := fun r => nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 0 r p) hA0
    (fun r _ => nablaKRm04NormSqIntrinsic_nonneg (I := 𝓘(ℝ, E)) X.data.S 0 r p) ?_ s hs s' hs'
  · rw [finalWindowShi_rmNorm_eq, finalWindowShi_rmNorm_eq]
    exact hlip
  intro r hr
  have hrw : r ∈ Icc (T - τ) T := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨d, hd, hdb⟩ := finalWindowShi_rmNormSq_hasDerivAt_abs_le (I := 𝓘(ℝ, E))
    X.data.S X.data.isSolution (hreg hrw) p
  refine ⟨d, hd, hdb.trans ?_⟩
  set u := nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 0 r p with hu
  set w := nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 2 r p with hw
  have hu0 : 0 ≤ u := nablaKRm04NormSqIntrinsic_nonneg (I := 𝓘(ℝ, E)) X.data.S 0 r p
  have hsu : Real.sqrt u ≤ K := by
    have := hK0 r hrw
    rwa [finalWindowShi_rmNorm_eq] at this
  have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have huK : u ≤ K ^ 2 := by
    have := Real.sq_sqrt hu0
    nlinarith
  have hw2 : Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (4 + 2) * w) ≤ N * A₂ := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (hshi r hr) hN0
  calc c * Real.sqrt u * u + 2 * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (4 + 2) * w) *
        Real.sqrt u)
      ≤ c * Real.sqrt u * K ^ 2 + 2 * (N * A₂ * Real.sqrt u) := by
        gcongr
    _ = A * Real.sqrt u := by ring

end RicciFlow.Bamler.Structure
