/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalFrameForcing
import RicciFlow.Analysis.Sobolev.ScalarH1Directional
import RicciFlow.Analysis.Sobolev.VectorH1GradientContraction

/-! # Completed local first-order forcing: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual local forcing formula on every native completed vector H1 input. -/
def completedFrameForcingContract (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) {n : ℕ}
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  ∃ hlocal : localFrameForcingContract g Γ A V ξ W,
    let hframe := hlocal.choose
    let a := hframe.choose
    let b := hframe.choose_spec.choose
    let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
    ∃! L : Fin n → (TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0),
      (∀ j (U : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        scalarH1ToL2 g (L j (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
          =ᵐ[riemannianVolumeMeasure I M g] fun x => mvfderiv I (ξ j) x (U.val x)) ∧
      ∀ u, ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F u x = (∑ j, scalarH1ToL2 g (L j u) x * (a j).val x) +
          ∑ j, ∑ l, g.inner x (scalarGlobalGradient g (L j u) x) ((V l).val x) *
            (b j l).val x

open private pairingCore from RicciFlow.Analysis.Sobolev.VectorH1GradientContraction
open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private lemma exists_coordinate (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport ξ) :
    ∃ L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0,
      ∀ U : Core (I := I) (M := M),
        L (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) =
          smoothToTensorH1Compl g 0 0 (pairingCore g (gradG g ξ) U) := by
  obtain ⟨B, C, hB, hb, _, _, L, hL, _⟩ :=
    exists_vectorH1GradientContraction_of_compactSupport g ξ ξ.contMDiff hc
  refine ⟨L, ?_⟩
  intro U
  apply scalarH1ToL2_injective g
  have he := congrArg (fun R : TensorH1Compl g 1 0 →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
      R (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) hL.1
  change scalarH1ToL2 g (L _) = _ at he
  rw [he, ContinuousLinearMap.comp_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    vectorL2GradientContraction_core, scalarH1ToL2_smoothToTensorH1Compl]
  apply Lp.ext
  filter_upwards [(memLp_compactTangent_contraction g ξ ξ.contMDiff U).coeFn_toLp,
    (SmoothCcTensor.memLp_scalar0 g (pairingCore g (gradG g ξ) U).toCcTensor 2).coeFn_toLp]
    with x hx hy
  rw [hx, hy]
  simp only [pairingCore, LinearMap.coe_mk, AddHom.coe_mk, SmoothCcTensor.scalar0_ofScalar]
  rfl

private lemma coordinate_core (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (U : Core (I := I) (M := M)) :
    scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (pairingCore g (gradG g ξ) U))
      =ᵐ[riemannianVolumeMeasure I M g] fun x => mvfderiv I ξ x (U.val x) := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  filter_upwards [(SmoothCcTensor.memLp_scalar0 g
    (pairingCore g (gradG g ξ) U).toCcTensor 2).coeFn_toLp] with x hx
  rw [hx]
  simp only [pairingCore, LinearMap.coe_mk, AddHom.coe_mk,
    SmoothCcTensor.scalar0_ofScalar, mvfderiv_real_eq_mfderiv]
  exact inner_gradFun g ξ x (U.val x)

omit [I.Boundaryless] in
private lemma exists_multiplier (g : SmoothRiemannianMetric I M)
    (a : compactlySupportedSmoothFunctions I M) :
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ u, P u =ᵐ[riemannianVolumeMeasure I M g] fun x => u x * a.val x := by
  obtain ⟨B, hb⟩ := a.property.exists_bound_of_continuous a.val.property.continuous
  have ha (x) : |a.val x| ≤ B := by simpa only [Real.norm_eq_abs] using hb x
  refine ⟨scalarLpMul g a.val a.val.property B ha, ?_⟩
  intro u
  filter_upwards [(mul_memLp g a.val a.val.property B ha (Lp.memLp u)).coeFn_toLp]
    with x hx
  exact hx.trans (mul_comm _ _)

private lemma sum_realization {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Fintype ι] (f : ι → Lp ℝ 2 μ) (v : ι → X → ℝ)
    (h : ∀ i, f i =ᵐ[μ] v i) : (∑ i, f i) =ᵐ[μ] fun x => ∑ i, v i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f, ae_all_iff.mpr h] with x hx hh
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hh i))

private lemma extend_on_open (g : SmoothRiemannianMetric I M) (W : Set M) (hW : IsOpen W)
    (F R : TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hcore : ∀ U : Core (I := I) (M := M),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x =
          R (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x)
    (u : TensorH1Compl g 1 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W → F u x = R u x := by
  let μ := riemannianVolumeMeasure I M g
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict W) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  have hJ (f : Lp ℝ 2 μ) : J f =ᵐ[μ.restrict W] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := W))) f
  have he : J (F u) = J (R u) := by
    refine (denseRange_compactTangentTensorH1 g).induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    apply Lp.ext
    filter_upwards [hJ (F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)),
      hJ (R (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)),
      ae_restrict_of_ae (hcore U), ae_restrict_mem hW.measurableSet]
      with x hx hy hh hw
    exact hx.trans ((hh hw).trans hy.symm)
  apply (ae_restrict_iff' hW.measurableSet).mp
  filter_upwards [hJ (F u), hJ (R u)] with x hx hy
  exact hx.symm.trans ((congrArg (fun f : Lp ℝ 2 (μ.restrict W) => f x) he).trans hy)

/-- Density in restricted physical L2 extends the unchanged local forcing formula to H1. -/
theorem completed_frame_forcing (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) (n : ℕ)
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯)
    (W : Set M) (hW : IsOpen W) (hc : ∀ j, HasCompactSupport (ξ j))
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) :
    completedFrameForcingContract g Γ A V ξ W := by
  classical
  let hlocal := local_frame_forcing g Γ A V ξ W hW hspan
  refine ⟨hlocal, ?_⟩
  dsimp only
  let a := hlocal.choose.choose
  let b := hlocal.choose.choose_spec.choose
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  choose L hL using fun j => exists_coordinate g (ξ j) (hc j)
  let D := fun l => (scalar_h1_directional g (V l)).2.choose
  choose P hP using fun j => exists_multiplier g (a j)
  choose Q hQ using fun j l => exists_multiplier g (b j l)
  let R : TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (∑ j, (P j).comp ((scalarH1ToL2 g).comp (L j))) +
      ∑ j, ∑ l, (Q j l).comp ((D l).comp (L j))
  have hR (u) : R u =ᵐ[riemannianVolumeMeasure I M g]
      fun x => (∑ j, scalarH1ToL2 g (L j u) x * (a j).val x) +
        ∑ j, ∑ l, D l (L j u) x * (b j l).val x := by
    have h1 := sum_realization (fun j => P j (scalarH1ToL2 g (L j u)))
      (fun j x => scalarH1ToL2 g (L j u) x * (a j).val x) (fun j => hP j _)
    have h2 := sum_realization (fun j => ∑ l, Q j l (D l (L j u)))
      (fun j x => ∑ l, D l (L j u) x * (b j l).val x)
      (fun j => sum_realization (fun l => Q j l (D l (L j u)))
        (fun l x => D l (L j u) x * (b j l).val x) (fun l => hQ j l _))
    simp only [R, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply]
    exact (Lp.coeFn_add _ _).trans (h1.add h2)
  have hcoordinate (j) (U : Core (I := I) (M := M)) :
      scalarH1ToL2 g (L j (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
        =ᵐ[riemannianVolumeMeasure I M g] fun x => mvfderiv I (ξ j) x (U.val x) := by
    rw [hL j U]
    exact coordinate_core g (ξ j) U
  have hderivative (j l) (U : Core (I := I) (M := M)) :
      D l (L j (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
        =ᵐ[riemannianVolumeMeasure I M g]
          fun x => mvfderiv I (fun y => mvfderiv I (ξ j) y (U.val y)) x ((V l).val x) := by
    rw [hL j U]
    have hh := (scalar_h1_directional g (V l)).2.choose_spec.1.2.2
      (pairingCore g (gradG g (ξ j)) U)
    have hφ : TensorRSField.scalar0 (pairingCore g (gradG g (ξ j)) U).toCcTensor.toSection =
        fun y => mvfderiv I (ξ j) y (U.val y) := by
      funext y
      simp only [pairingCore, LinearMap.coe_mk, AddHom.coe_mk,
        SmoothCcTensor.scalar0_ofScalar, mvfderiv_real_eq_mfderiv]
      exact inner_gradFun g (ξ j) y (U.val y)
    rw [hφ] at hh
    exact hh
  have hext (u) : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W → F u x = R u x := by
    apply extend_on_open g W hW F R _ u
    intro U
    filter_upwards [hlocal.choose_spec U,
      hR (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩),
      ae_all_iff.mpr (fun j => hcoordinate j U),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l => hderivative j l U))]
      with x hx hr hv hd
    intro hw
    exact (hx hw).trans (hr.trans (by simp only [hv, hd, a, b])).symm
  refine ⟨L, ⟨hcoordinate, ?_⟩, ?_⟩
  · intro u
    have hd : ∀ j l, D l (L j u) =ᵐ[riemannianVolumeMeasure I M g]
        fun x => g.inner x (scalarGlobalGradient g (L j u) x) ((V l).val x) :=
      fun j l => (scalar_h1_directional g (V l)).2.choose_spec.1.1 (L j u)
    filter_upwards [hext u, hR u,
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hd j))] with x hx hr hd
    intro hw
    exact (hx hw).trans (hr.trans (by simp only [hd, a, b]))
  · intro L' hL'
    funext j
    ext u
    refine (denseRange_compactTangentTensorH1 g).induction_on u
      (isClosed_eq (L' j).continuous (L j).continuous) ?_
    intro U
    apply scalarH1ToL2_injective g
    apply Lp.ext
    exact (hL'.1 j U).trans (hcoordinate j U).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
