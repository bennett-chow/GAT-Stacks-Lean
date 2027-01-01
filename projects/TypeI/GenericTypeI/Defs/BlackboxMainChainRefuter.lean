module

public import GenericTypeI.Defs.BlackboxMainChainDrafts
public import GenericTypeI.Defs.BlackboxMainChainDraftsTwo
public import GenericTypeI.Defs.Blackbox5Preview
public import GenericTypeI.Defs.Blackbox4Preview
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Construction
public import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
public import DifferentialGeometry.Geometry.Operator.Hessian.Linearity
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Adversarial refuter audit for the main-chain black-box drafts

This file records formal findings about `GenericTypeI.Defs.BlackboxMainChainDrafts` and
`GenericTypeI.Defs.BlackboxMainChainDraftsTwo` (packet `w17-b2-refute-mainchain-bb`).

It proves:

* `KLCor40_1Statement` forces every two-dimensional ancient κ-solution to be diffeomorphic
  to the round two-sphere, although the source's Corollary 40.1 assumes orientedness;
* the factor used by `rescaledAt` in `BrendleProp3_1Statement` is the distance factor rather
  than the metric factor (the distance factor must be squared to obtain the metric factor);
* concrete non-vacuity witnesses (flat three-torus, Bryant model, exact shrinking cylinder);
* the candidate `f = 0` on the unit round three-sphere with the zero potential fails the
  fixed-potential constancy clause of `YZProp4_1Statement` (`W(1/2) = 0`, `W(1) > 0`);
  this refutes only that candidate, not the general existential clause;
* `FConvergesOnCompactIntervalsWithin` is vacuous when the limit time interval is empty.

No statement from the drafts is assumed as an axiom, and no `sorry` or `native_decide` is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace GenericTypeI.Audit

universe u

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Soliton

/-! ## 1. KL Corollary 40.1 omits the source's orientation hypothesis -/

/-- The manifold underlying `F` is diffeomorphic to the round two-sphere. -/
def IsDiffeomorphicToRoundTwoSphere
    {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} (𝓡 2) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F.M := F.charted
  letI : IsManifold (𝓡 2) ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  Nonempty (F.M ≃ₘ⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The literal conclusion of `KLCor40_1Statement` forces every two-dimensional ancient
κ-solution to be diffeomorphic to the round two-sphere. -/
theorem klCor40_1_forces_sphere
    (h : BlackboxDrafts.KLCor40_1Statement.{u})
    {κ : ℝ} {D : RealTimeInterval}
    {F : PointedFlowData.{u, 0, 0} (𝓡 2) D}
    (hF : IsAncientKappaSolution (I := 𝓡 2) κ F) :
    IsDiffeomorphicToRoundTwoSphere F := by
  unfold IsDiffeomorphicToRoundTwoSphere
  obtain ⟨c, hc, e, he⟩ := h κ D F hF
  exact ⟨e⟩

/-- Consequently the literal statement rules out every two-dimensional ancient κ-solution
whose underlying manifold is not diffeomorphic to the round two-sphere. -/
theorem klCor40_1_excludes_nonsphere
    (h : BlackboxDrafts.KLCor40_1Statement.{u})
    {κ : ℝ} {D : RealTimeInterval}
    {F : PointedFlowData.{u, 0, 0} (𝓡 2) D}
    (hF : IsAncientKappaSolution (I := 𝓡 2) κ F)
    (hnot : ¬ IsDiffeomorphicToRoundTwoSphere F) : False :=
  hnot (klCor40_1_forces_sphere h hF)

/-! ## 2. Brendle Proposition 3.1: the rescaling factor is squared -/

/-- `scaleMetric c` multiplies the metric tensor by `c`.  A dilation of distances by
`(-t)^(-1/2)` must therefore multiply the metric by `((-t)^(-1/2))^2 = (-t)⁻¹`, not by
`(-t)^(-1/2)`. -/
theorem rescale_factor_sq {t : ℝ} (ht : t < 0) :
    ((-t) ^ (-(1 : ℝ) / 2)) ^ 2 = (-t)⁻¹ := by
  have hpos : 0 < -t := by linarith
  rw [sq, ← Real.rpow_add hpos]
  norm_num
  rw [Real.rpow_neg hpos.le, Real.rpow_one, neg_inv]

/-- The factor used by `rescaledAt` differs from the source factor at `t = -2`. -/
theorem rescale_factor_ne :
    ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ≠ (2 : ℝ) ^ (-(1 : ℝ)) := by
  intro h
  have hsq : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ (-(1 : ℝ))) ^ 2 := by
    rw [h]
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 2⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
  rw [h2] at hsq
  have hsq2 : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 2⁻¹ := by
    simpa using rescale_factor_sq (t := -2) (by norm_num : (-2 : ℝ) < 0)
  rw [h] at hsq2
  norm_num at hsq2

/-! ## 3. Concrete non-vacuity witnesses -/

/-- The static flat three-torus is a super Ricci flow. -/
theorem flatTorus_superRicciFlow :
    ∃ (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓡 3) (M := GenericTypeI.BamLongFlatTorus.FlatTorus3) D),
      IsSuperRicciFlow (n := 3) (M := GenericTypeI.BamLongFlatTorus.FlatTorus3) S := by
  let D : RealTimeInterval := RealTimeInterval.openClosed (-1) 0 0 (by norm_num)
  let S : SolutionOn (I := 𝓡 3) (M := GenericTypeI.BamLongFlatTorus.FlatTorus3) D :=
    SolutionOn.const (I := 𝓡 3) (M := GenericTypeI.BamLongFlatTorus.FlatTorus3)
      GenericTypeI.BamLongFlatTorus.flatTorusMetric D
  refine ⟨D, S, ?_⟩
  intro t ht x v
  change 0 ≤ derivWithin (fun _ : ℝ =>
      (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x v) v) D.carrier t +
    2 * ((ricciTensor (I := 𝓡 3) GenericTypeI.BamLongFlatTorus.flatTorusMetric x) v) v
  rw [show (fun _ : ℝ => (GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x v) v) =
    Function.const ℝ ((GenericTypeI.BamLongFlatTorus.flatTorusMetric.inner x v) v) from rfl,
    derivWithin_const]
  rw [GenericTypeI.BamLongFlatTorus.flatTorus_ricci_zero x v v]
  simp

/-- A Bryant steady soliton with positive sectional curvature exists. -/
theorem bryant_model_witness :
    ∃ (h : SmoothRiemannianMetric (𝓘(ℝ, BryantSpace)) BryantSpace)
      (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯),
      IsBryantSoliton h f ∧
        DifferentialGeometry.RicciFlow.Soliton.HasPositiveSectionalCurvature h :=
  ⟨DifferentialGeometry.RicciFlow.Soliton.bryantMetric,
    DifferentialGeometry.RicciFlow.Soliton.bryantPotential,
    DifferentialGeometry.RicciFlow.Soliton.isBryantSoliton_bryant,
    DifferentialGeometry.RicciFlow.Soliton.bryantSoliton_posCurv _ _
      DifferentialGeometry.RicciFlow.Soliton.isBryantSoliton_bryant⟩

/-- The exact shrinking cylinder is a noncompact ancient κ-solution. -/
theorem cylinder_ancientKappa_witness :
    ∃ κ : ℝ, 0 < κ ∧
      IsAncientKappaSolution (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) κ
        GenericTypeI.BrendleCylinder.cylinderFlow :=
  GenericTypeI.BrendleCylinder.brendle_nonvacuity_cylinder.2

/-! ## 4. Candidate-potential counterexample for YZ Proposition 4.1 -/

section WFunctionalCounterexample

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SigmaCompactSpace M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- For a three-dimensional metric of scalar curvature `6`, the zero potential gives `W = 0`
at `τ = 1/2`. -/
theorem bamlerWFunctional_zero_of_scalar_eq_six
    (g : SmoothRiemannianMetric (𝓡 3) M)
    (hR : ∀ x : M, metricScalarAt (I := 𝓡 3) g x = 6) :
    DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3) (M := M)
      g (fun _ => 0) (1 / 2 : ℝ) = 0 := by
  have hgrad : (fun x : M =>
      ((g.inner x) (gradientFun (I := 𝓡 3) g (fun _ => 0) x))
        (gradientFun (I := 𝓡 3) g (fun _ => 0) x)) = (fun _ => 0) := by
    funext x
    rw [gradientFun_const]
    simp
  unfold DifferentialGeometry.RicciFlow.bamlerWFunctional
  rw [hgrad]
  unfold DifferentialGeometry.RicciFlow.Entropy.wFunctional
    DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 from by simp]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp [DifferentialGeometry.RicciFlow.Entropy.wEntropyBracket,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensity,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor, hR]
    norm_num
  · simp [DifferentialGeometry.RicciFlow.Entropy.perelmanDensity,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor]
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

/-- For a compact three-dimensional metric of scalar curvature `6`, the zero potential gives
positive `W` at `τ = 1`. -/
theorem bamlerWFunctional_pos_of_scalar_eq_six [CompactSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric (𝓡 3) M)
    (hR : ∀ x : M, metricScalarAt (I := 𝓡 3) g x = 6) :
    0 < DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3) (M := M)
      g (fun _ => 0) (1 : ℝ) := by
  have hgrad : (fun x : M =>
      ((g.inner x) (gradientFun (I := 𝓡 3) g (fun _ => 0) x))
        (gradientFun (I := 𝓡 3) g (fun _ => 0) x)) = (fun _ => 0) := by
    funext x
    rw [gradientFun_const]
    simp
  unfold DifferentialGeometry.RicciFlow.bamlerWFunctional
  rw [hgrad]
  unfold DifferentialGeometry.RicciFlow.Entropy.wFunctional
    DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 from by simp]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp only [DifferentialGeometry.RicciFlow.Entropy.wEntropyBracket,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensity,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor, hR]
    rw [integral_const]
    have hnn : 0 ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-0) :=
      mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) _)
        (Real.exp_nonneg _)
    have hp : 0 < (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-0) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi) _)
        (Real.exp_pos _)
    have hc : 0 <
        (ENNReal.ofReal ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-0))).toReal := by
      rw [ENNReal.toReal_ofReal hnn]
      exact hp
    have hvol : 0 <
        (Integral.Measure.riemannianVolumeMeasure (I := 𝓡 3) (M := M) g).real univ := by
      obtain ⟨v, hv, hle⟩ :=
        DifferentialGeometry.exists_pos_ofReal_le_riemannianVolumeMeasure_univ
          (I := 𝓡 3) (M := M) g
      have hne : Integral.Measure.riemannianVolumeMeasure (I := 𝓡 3) (M := M) g univ ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hv) hle)
      let hfin := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (I := 𝓡 3) (M := M) g
      have htop : Integral.Measure.riemannianVolumeMeasure (I := 𝓡 3) (M := M) g univ ≠ ⊤ :=
        hfin.measure_univ_lt_top.ne
      exact ENNReal.toReal_pos hne htop
    have hc' : 0 <
        (ENNReal.ofReal ((4 * Real.pi * 1).rpow (-(↑(3 : ℕ) : ℝ) / 2) *
          Real.exp (-0))).toReal := by
      simpa using hc
    have hbracket : (0 : ℝ) < 1 * (6 + 0) + 0 - (↑(3 : ℕ) : ℝ) := by norm_num
    simp only [smul_eq_mul]
    nlinarith [hc', hvol, hbracket]
  · simp [DifferentialGeometry.RicciFlow.Entropy.perelmanDensity,
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor]
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

end WFunctionalCounterexample

/-- On the unit round three-sphere with the zero potential, `W(1/2) = 0` while `W(1) > 0`. -/
theorem bamlerWFunctional_roundThreeSphere_nonconst :
    DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) (fun _ => 0) (1 / 2 : ℝ) ≠
    DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) (fun _ => 0) (1 : ℝ) := by
  have hR : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      metricScalarAt (I := 𝓡 3)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) x = 6 := by
    intro x
    have h := metricScalarAt_roundMetric_eq (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (by norm_num : 0 < 3) x
    norm_num at h
    exact h
  have h1 := bamlerWFunctional_zero_of_scalar_eq_six
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g := roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) hR
  have h2 := bamlerWFunctional_pos_of_scalar_eq_six
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g := roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) hR
  rw [h1]
  exact ne_of_lt h2

/-- The zero potential on the unit round three-sphere is a genuine positive gradient shrinking
soliton potential. -/
def zeroSmoothFunThree :
    C^∞⟮𝓡 3, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; ℝ⟯ :=
  ⟨fun _ => 0, contMDiff_const⟩

theorem gradientRicciSoliton_roundThreeSphere_zero :
    gradientRicciSoliton (I := 𝓡 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) zeroSmoothFunThree 4 := by
  intro x v w
  rw [roundMetric_ricciTensor]
  have h0 : hessFun (I := 𝓡 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      (fun y => zeroSmoothFunThree y) x v w = 0 := by
    have h := hessFun_mul_add_const (I := 𝓡 3)
      (g := roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      (w := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (1 : ℝ))
      contMDiff_const (0 : ℝ) (0 : ℝ) x v w
    simpa [zeroSmoothFunThree] using h
  rw [h0]
  norm_num

/-- There is a genuine three-dimensional positive gradient shrinking soliton at whose fixed
potential Bamler's `W`-functional is not constant in `τ`.  This is the clause used in
`YZProp4_1Statement`. -/
theorem no_fixed_potential_constant_W_of_roundThreeSphere :
    ∃ (g : SmoothRiemannianMetric (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (f : C^∞⟮𝓡 3, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; ℝ⟯),
      gradientRicciSoliton (I := 𝓡 3) g f 4 ∧
        ¬ ∃ WInf : ℝ, ∀ τ : ℝ, 0 < τ →
          DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3) g f τ = WInf := by
  refine ⟨roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3), zeroSmoothFunThree,
    gradientRicciSoliton_roundThreeSphere_zero, ?_⟩
  rintro ⟨WInf, hW⟩
  have h1 := hW (1 / 2) (by norm_num)
  have h2 := hW 1 (by norm_num)
  have h12 : DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      (⇑zeroSmoothFunThree) (1 / 2 : ℝ) =
    DifferentialGeometry.RicciFlow.bamlerWFunctional (I := 𝓡 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      (⇑zeroSmoothFunThree) (1 : ℝ) := by
    rw [h1, h2]
  exact bamlerWFunctional_roundThreeSphere_nonconst
    (by simpa [zeroSmoothFunThree] using h12)

/-! ## 5. The `F`-convergence conclusion is vacuous on an empty limit interval -/

/-- Restriction of a metric-flow pair to the empty time set. -/
def emptyMetricFlowPair (P : MetricFlowPair.{u}) : MetricFlowPair.{u} :=
  P.restrict ∅ (empty_subset _) (by simp)

/-- The restricted pair has empty ambient time interval. -/
theorem emptyMetricFlowPair_I (P : MetricFlowPair.{u}) : (emptyMetricFlowPair P).I = ∅ := rfl

/-- If the limit time interval is empty, `FConvergesOnCompactIntervalsWithin` is vacuous:
every compact subinterval condition has a false premise. -/
theorem fConvergesOnCompactIntervalsWithin_of_empty_limit
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (hI : P_lim.I = ∅) :
    FConvergesOnCompactIntervalsWithin P P_lim C J := by
  have hfalse : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ P_lim.I → False := by
    intro a b hab hsub
    have hmem : a ∈ P_lim.I := hsub ⟨le_rfl, hab⟩
    rw [hI] at hmem
    exact hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab hsub
    exact (hfalse a b hab hsub).elim
  · intro a b hab hsub
    exact (hfalse a b hab hsub).elim
  · intro a b hab hsub
    exact (hfalse a b hab hsub).elim
  · intro a b hab hsub
    exact (hfalse a b hab hsub).elim

/-- The constant sequence at an empty limit pair satisfies the draft's `F`-convergence
conclusion, with no reference to the actual geometry. -/
theorem bamCompact_conclusion_admits_empty_limit (P : MetricFlowPair.{u}) :
    ∃ (P_lim : MetricFlowPair.{u})
      (C : SeqPairCorrespondence (fun _ : ℕ => P_lim) P_lim),
      P_lim.I = ∅ ∧
        FConvergesOnCompactIntervalsWithin (fun _ : ℕ => P_lim) P_lim C ∅ := by
  refine ⟨emptyMetricFlowPair P, SeqPairCorrespondence.reflOver _, rfl, ?_⟩
  exact fConvergesOnCompactIntervalsWithin_of_empty_limit
    (fun _ : ℕ => emptyMetricFlowPair P) (emptyMetricFlowPair P)
    (SeqPairCorrespondence.reflOver _) ∅ rfl

end GenericTypeI.Audit
