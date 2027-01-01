/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffAdjointLimit
import RicciFlow.VolumeDichotomy.IshiiAdjointLimit
import RicciFlow.VolumeDichotomy.RegularityHormanderEuclidean
import Mathlib.Topology.MetricSpace.Thickening

/-! # Extending a bounded distributional heat solution across a fixed spatial set -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem smooth_second_sub {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z v w : Z) :
    fderiv ℝ (fderiv ℝ (fun x => f x - g x)) z v w =
      fderiv ℝ (fderiv ℝ f) z v w - fderiv ℝ (fderiv ℝ g) z v w := by
  have eq : fderiv ℝ (fun x => f x - g x) = fun x => fderiv ℝ f x - fderiv ℝ g x :=
    funext fun x => fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [eq,fderiv_fun_sub ((hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private abbrev I (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)

private theorem adjoint_cutoff_sub {Ω : Set (ℝ × E)} (op : IsOpen Ω)
    {A : ℝ × E → Matrix (I E) (I E) ℝ} {β : ℝ × E → I E → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    {φ η : ℝ × E → ℝ} (sφ : ContDiff ℝ ∞ φ) (sη : ContDiff ℝ ∞ η)
    (sub : tsupport φ ⊆ Ω) (z : ℝ × E) :
    positiveSourceIshiiEuclideanAdjoint A β (fun y => φ y * (1 - η y)) z =
      positiveSourceIshiiEuclideanAdjoint A β φ z -
        positiveSourceIshiiEuclideanAdjoint A β (fun y => φ y * η y) z := by
  let a (b : ℝ × E → ℝ) := fun y => b y * φ y
  have sm (b : ℝ × E → ℝ) (sb : ContDiffOn ℝ ∞ b Ω) : ContDiff ℝ ∞ (a b) :=
    (sb.mul sφ.contDiffOn).contDiff_of_tsupport_subset op (tsupport_mul_subset_right.trans sub)
  have prod (b : ℝ × E → ℝ) : (fun y => b y * (φ y * (1 - η y))) =
      fun y => a b y - b y * (φ y * η y) := by funext y; dsimp [a]; ring
  have se (b : ℝ × E → ℝ) (sb : ContDiffOn ℝ ∞ b Ω) :
      ContDiff ℝ ∞ (fun y => b y * (φ y * η y)) := by
    simpa only [a,mul_assoc] using (sm b sb).mul sη
  let d (i : I E) : ℝ × E := (0,chartModelBasis E i)
  have aa (i j : I E) := smooth_second_sub (sm _ (sA i j)) (se _ (sA i j)) z (d j) (d i)
  have bb (i : I E) := DFunLike.congr_fun (fderiv_fun_sub
    ((sm _ (sB i)).differentiable (by simp) z) ((se _ (sB i)).differentiable (by simp) z)) (d i)
  have tt := DFunLike.congr_fun (fderiv_fun_sub (sφ.differentiable (by simp) z)
    ((sφ.mul sη).differentiable (by simp) z)) ((1,0) : ℝ × E)
  have tfn : (fun y => φ y * (1 - η y)) = fun y => φ y - φ y * η y := by funext y; ring
  unfold positiveSourceIshiiEuclideanAdjoint
  simp_rw [prod]
  rw [tfn]
  dsimp only [d,a] at aa bb
  simp only [a,aa,bb,tt,sub_apply,Finset.sum_sub_distrib]
  ring

/-- If a bounded heat solution satisfies the adjoint tests off the stationary spatial
exceptional set, cutoff costs through second order suffice for the original, unpunctured
Weyl hypothesis. The regularity and bounds of the solution are required only locally. -/
theorem regularityHormanderEuclideanEquation_of_spatial_cutoffs
    {Ω : Set (ℝ × E)} (op : IsOpen Ω) {S : Set E}
    {A : ℝ × E → Matrix (I E) (I E) ℝ} {β : ℝ × E → I E → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) {u : ℝ × E → ℝ}
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := E))))
    (bounded : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ z ∈ C, ‖u z‖ ≤ B)
    (weak : RegularityHormanderEuclideanEquation A β u (Ω \ (Prod.snd ⁻¹' closure S)))
    {h : ℕ → E → ℝ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (sm : ∀ n, ContDiff ℝ ∞ (h n))
    (one : ∀ n x, x ∈ thickening (r n) S → h n x = 1)
    (jets : ∀ v w : E,
      let cost n x := ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ + ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖
      (∀ᶠ n in atTop, Integrable (cost n) (modelHaar (E := E))) ∧
        Tendsto (fun n => ∫ x, cost n x ∂modelHaar (E := E)) atTop (𝓝 0)) :
    RegularityHormanderEuclideanEquation A β u Ω := by
  classical
  let μ := (volume : Measure ℝ).prod (modelHaar (E := E))
  have localInt : LocallyIntegrableOn u Ω μ := by
    apply (locallyIntegrableOn_iff op.isLocallyClosed).mpr
    intro C sub compact
    obtain ⟨B,bd⟩ := bounded C compact sub
    exact (integrableOn_const (μ := μ) compact.measure_lt_top.ne (C := B)).mono'
      (meas.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_forall_mem compact.measurableSet bd)
  refine ⟨localInt,?_⟩
  intro φ sφ compact sub
  let adj := positiveSourceIshiiEuclideanAdjoint A β
  let η (n : ℕ) := fun p : ℝ × E => h n p.2
  have se n : ContDiff ℝ ∞ (η n) := (sm n).comp contDiff_snd
  let error n := fun z => φ z * η n z
  let good n := fun z => φ z * (1 - η n z)
  have sg n : ContDiff ℝ ∞ (good n) := sφ.mul (contDiff_const.sub (se n))
  have support (n) : tsupport (good n) ⊆ Ω \ (Prod.snd ⁻¹' closure S) := by
    intro z hz
    refine ⟨sub (tsupport_mul_subset_left hz),?_⟩
    intro hbad
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    have near := (isOpen_thickening.preimage continuous_snd).mem_nhds
      (show z ∈ Prod.snd ⁻¹' thickening (r n) S from closure_subset_thickening (hr n) S hbad)
    filter_upwards [near] with y hy
    simp [good,η,one n _ hy]
  have integrable (ψ) (sψ : ContDiff ℝ ∞ ψ) (sc : HasCompactSupport ψ) (ss : tsupport ψ ⊆ Ω) :
      Integrable (fun z => u z * adj ψ z) μ := by
    have c := continuous_ishiiEuclideanAdjoint_test op (fun i j => (sA i j).of_le (by simp))
      (fun i => (sB i).of_le (by simp)) (sψ.of_le (by simp)) ss
    have cap := sc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (ishiiEuclideanAdjoint_test_support A β ψ)
    obtain ⟨B,bd⟩ := cap.exists_bound_of_continuousOn c.continuousOn
    have hi := (localInt.integrableOn_compact_subset
      ((ishiiEuclideanAdjoint_test_support A β ψ).trans ss) cap).mul_bdd
      (c.aestronglyMeasurable) (ae_restrict_of_forall_mem cap.measurableSet bd)
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport (adj ψ)) hi
    intro z hz
    change u z * adj ψ z = 0
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have remove (ψ : ℝ × E → ℝ) (D : Set (ℝ × E)) (hs : tsupport ψ ⊆ D) :
      (∫ z in D, u z * adj ψ z ∂μ) = ∫ z, u z * adj ψ z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have outside : z ∉ tsupport (adj ψ) := fun h => hz (hs (ishiiEuclideanAdjoint_test_support
        A β ψ h))
      rw [image_eq_zero_of_notMem_tsupport outside,mul_zero]
  have equal (n : ℕ) : (∫ z, u z * adj φ z ∂μ) = ∫ z, u z * adj (error n) z ∂μ := by
    have ident : (fun z => u z * adj (good n) z) =
        fun z => u z * adj φ z - u z * adj (error n) z := by
      funext z
      rw [show adj (good n) z = adj φ z - adj (error n) z from
        adjoint_cutoff_sub op sA sB sφ (se n) sub z,mul_sub]
    have zero := weak.2 (good n) (sg n) compact.mul_right (support n)
    rw [remove _ _ (support n),ident,integral_sub (integrable φ sφ compact sub)
      (integrable (error n) (sφ.mul (se n)) compact.mul_right (tsupport_mul_subset_left.trans sub))]
      at zero
    exact sub_eq_zero.mp zero
  have vanishes := spatial_cutoff_adjoint_pairing_tendsto_zero op sA sB sφ compact sub meas
    (bounded _ compact.isCompact sub) sm jets
  rw [remove _ _ sub]
  exact tendsto_nhds_unique tendsto_const_nhds
    (vanishes.congr fun n => (equal n).symm)

end RicciFlow.VolumeDichotomy
