/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.InitialCapDissipation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-!
# The bounded rescaled-time contradiction after point selection

An explicit fixed initial-ball curvature cap, vanishing initial curvature,
and diverging spatial buffers imply one eventual small-curvature estimate on
the entire closed time slab. These are intermediate point-selection data,
not surrogate initial hypotheses for the final pseudolocality theorem.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u uE uH
namespace RicciFlow.Pseudolocality

/-- One index makes the finite-cutoff majorant small for every time in a bounded window. -/
theorem curvature_cutoff_majorant_eventually_small
    {d : ℕ} (hd : 1 ≤ d) {Q Csq B : ℝ} (hQ : 0 ≤ Q) (hCsq : 0 ≤ Csq)
    {A w : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hw : ∀ i, 0 ≤ w i)
    (hAlim : Tendsto A atTop (𝓝 0)) (hwlim : Tendsto w atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) B,
      Real.exp ((rmTowerCost d 0 * Q) * t) *
        (A i + (18 * curvatureCutoffError d Q Csq (w i) * Q ^ 2) * t) < η := by
  have he := (curvatureCutoffError_tendsto d Q Csq).comp hwlim
  have hl : Tendsto (fun i => Real.exp ((rmTowerCost d 0 * Q) * B) *
      (A i + (18 * curvatureCutoffError d Q Csq (w i) * Q ^ 2) * B)) atTop (𝓝 0) := by
    simpa using (hAlim.add (((he.const_mul 18).mul_const (Q ^ 2)).mul_const B)).const_mul
      (Real.exp ((rmTowerCost d 0 * Q) * B))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually_lt_const hη)
  refine ⟨N, fun i hi t ht => lt_of_le_of_lt ?_ (hN i hi)⟩
  have he0 := curvatureCutoffError_nonneg hd hQ hCsq (hw i)
  have hcoeff : 0 ≤ 18 * curvatureCutoffError d Q Csq (w i) * Q ^ 2 := by positivity
  have hr : 0 ≤ rmTowerCost d 0 * Q := mul_nonneg (rmTowerCost_nonneg _ _) hQ
  exact mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hcoeff))
    (add_nonneg (hA i) (mul_nonneg hcoeff ht.1)) (Real.exp_pos _).le

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- The bounded-time point-selected branch on actual varying closed Ricci flows.
One index controls every point of the inner moving ball and both time faces. -/
theorem eventual_curvatureNormSq_small_of_initial_caps
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, PreconnectedSpace (F i).M]
    {T L w A : ℕ → ℝ} {Q Csq B : ℝ}
    (hT : ∀ i, 0 < T i) (hTB : ∀ i, T i ≤ B) (hw : ∀ i, 1 ≤ w i)
    (hQ : 0 ≤ Q) (hA : ∀ i, 0 ≤ A i) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hbuffer : ∀ i, 2 * w i ≤
      Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * T i)) * L i)
    (hslab : ∀ i, Icc 0 (T i) ⊆ (D i).carrier)
    (hreg : ∀ i, Ioo 0 (T i) ⊆ (D i).regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (F i).S.base.metric 0 (T i))
    (hinit : ∀ i, ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint (L i),
      nablaKRm04NormSqIntrinsic (F i).S 0 0 x ≤ A i)
    (hcap : ∀ i, ∀ t ∈ Icc 0 (T i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint (L i),
        curvatureNorm ((F i).S.base.metric t) x ≤ Q)
    (hAlim : Tendsto A atTop (𝓝 0)) (hwlim : Tendsto w atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (0 : ℝ) (T i),
      ∀ x ∈ riemannianClosedBallOf ((F i).S.base.metric t) (F i).basepoint (w i),
        nablaKRm04NormSqIntrinsic (F i).S 0 t x < η := by
  have hd : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨N, hN⟩ := curvature_cutoff_majorant_eventually_small hd hQ hCsq
    hA (fun i => (by norm_num : (0 : ℝ) ≤ 1).trans (hw i))
    hAlim hwlim hη
  refine ⟨N, fun i hi t ht x hx => ?_⟩
  have hh := curvatureNormSq_bound_of_initial_ball_cap (F i).S (F i).isSolution
    (hT i) (hw i) hQ (hA i) hCsq hsq (hbuffer i) (hslab i) (hreg i)
    (hg i) (F i).basepoint (hinit i) (hcap i) t ht x hx
  exact hh.trans_lt (hN i hi t ⟨ht.1, ht.2.trans (hTB i)⟩)

/-- Normalized unit-curvature poles cannot persist in the bounded-time branch. -/
theorem no_unit_curvature_poles_of_bounded_time_initial_caps
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, PreconnectedSpace (F i).M]
    {T L w A : ℕ → ℝ} {Q Csq B : ℝ}
    (hT : ∀ i, 0 < T i) (hTB : ∀ i, T i ≤ B) (hw : ∀ i, 1 ≤ w i)
    (hQ : 0 ≤ Q) (hA : ∀ i, 0 ≤ A i) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hbuffer : ∀ i, 2 * w i ≤
      Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * Q * T i)) * L i)
    (hslab : ∀ i, Icc 0 (T i) ⊆ (D i).carrier)
    (hreg : ∀ i, Ioo 0 (T i) ⊆ (D i).regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (F i).S.base.metric 0 (T i))
    (hinit : ∀ i, ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint (L i),
      nablaKRm04NormSqIntrinsic (F i).S 0 0 x ≤ A i)
    (hcap : ∀ i, ∀ t ∈ Icc 0 (T i),
      ∀ x ∈ riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint (L i),
        curvatureNorm ((F i).S.base.metric t) x ≤ Q)
    (hAlim : Tendsto A atTop (𝓝 0)) (hwlim : Tendsto w atTop atTop)
    (hpole : ∀ i, 1 ≤ nablaKRm04NormSqIntrinsic (F i).S 0 (T i) (F i).basepoint) :
    False := by
  obtain ⟨N, hN⟩ := eventual_curvatureNormSq_small_of_initial_caps D F hT hTB hw
    hQ hA hCsq hsq hbuffer hslab hreg hg hinit hcap hAlim hwlim
    (by norm_num : (0 : ℝ) < 1)
  have hh := hN N le_rfl (T N) ⟨(hT N).le, le_rfl⟩ (F N).basepoint
    (by simp [riemannianClosedBallOf, riemannianEDistOf_self])
  exact (not_lt_of_ge (hpole N)) hh

end RicciFlow.Pseudolocality
