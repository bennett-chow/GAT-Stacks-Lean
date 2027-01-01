import IndexTheory.Connection.RadialAlternatingTransport
import IndexTheory.Connection.RadialAlternatingSmoothNeighborhood
import DifferentialGeometry.Analysis.Calculus.FiniteDimension

/-! # Variable inputs in the canonical radial alternating transport -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def radialMap (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ) :
    (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) := by
  classical
  exact if hy : y ∈ radialTransportSectionDomain g p then
    ContinuousAlternatingMap.compContinuousLinearMapCLM (radialTransportInverseAt g p y hy)
  else 0

private theorem radialMap_apply (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ)
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialMap g p y k a = radialTransportAlternatingSection g p a y := by
  classical
  unfold radialMap radialTransportAlternatingSection
  split <;> rfl

private theorem radial_coord_differentiable
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let γ := fun s : ℝ => expMap g p (s • v)
    let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ t)
    DifferentiableWithinAt ℝ
      (fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (radialMap g p (γ s) k))
      (Icc (0 : ℝ) 1) t := by
  dsimp only
  let γ := fun s : ℝ => expMap g p (s • v)
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply differentiableWithinAt_clm_apply.mpr
  intro a
  have hA := radialTransportAlternatingSection_mdifferentiableOn_radial g p hv a t ht
  have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, radialTransportAlternatingSection g p a (γ s)⟩ :
      TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (e.mem_source.mpr he)).mp hA
  apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hc.2).congr_of_eventuallyEq
  · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    simp only [ContinuousLinearMap.comp_apply, radialMap_apply]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs _
  · simp only [ContinuousLinearMap.comp_apply, radialMap_apply]
    exact e.continuousLinearMapAt_apply_of_mem ℝ he _

/-- A differentiable input curve gives a differentiable transported form on the
closed radial segment, including its endpoint germs. -/
theorem radialTransportAlternatingSection_mdifferentiableWithinAt_variable
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {k : ℕ} {a : ℝ → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨expMap g p (s • v),
        radialTransportAlternatingSection g p (a s) (expMap g p (s • v))⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) t := by
  let γ := fun s : ℝ => expMap g p (s • v)
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (0 : ℝ) 1) t :=
    ((mdifferentiableWithinAt_totalSpace I _).mp
      (radialTransportAlternatingSection_mdifferentiableOn_radial g p hv
        (0 : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) t ht)).1
  apply (e.mdifferentiableWithinAt_totalSpace_iff I _ (e.mem_source.mpr he)).mpr
  refine ⟨hγ, ?_⟩
  have hB := radial_coord_differentiable g p hv k ht
  apply ((hB.clm_apply ha).mdifferentiableWithinAt).congr_of_eventuallyEq
  · filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    simp only [ContinuousLinearMap.comp_apply, radialMap_apply]
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hs _).symm
  · simp only [ContinuousLinearMap.comp_apply, radialMap_apply]
    exact (e.continuousLinearMapAt_apply_of_mem ℝ he _).symm

/-- Transporting a smooth input section in the fixed center fiber is smooth on
one common neighborhood, in every degree. -/
theorem radialTransportAlternatingSection_contMDiffOn_variable
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (a : M → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (V : Set M),
        ContMDiffOn I 𝓘(ℝ, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) ∞ a V →
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialTransportAlternatingSection g p (a y) y⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (U ∩ V) := by
  classical
  obtain ⟨U, hU, hp, hD, hs⟩ := radialTransportAlternatingSection_contMDiffOn g p
  refine ⟨U, hU, hp, hD, ?_⟩
  intro k a V ha
  let b := Module.finBasis ℝ (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, ∑ i, b.repr (a y) i • radialTransportAlternatingSection g p (b i) y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (U ∩ V) := by
    apply ContMDiffOn.sum_section
    intro i _
    exact (((b.coord i).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_right)).smul_section ((hs k (b i)).mono inter_subset_left))
  apply hsum.congr
  intro y hy
  congr 1
  rw [← radialMap_apply g p y k (a y)]
  conv_lhs => rw [← b.sum_repr (a y)]
  simp only [map_sum, map_smul, radialMap_apply]

/-- A varying form in the fixed center fiber differentiates through canonical
radial transport. The derivative is taken within the full closed radial segment. -/
theorem radialTransportAlternatingSection_derivAlongWithin_variable
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {k : ℕ} {a : ℝ → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) t) :
    ((LeviCivita g).alternating k).derivAlongWithin
      (fun s => expMap g p (s • v))
      (fun s => radialTransportAlternatingSection g p (a s) (expMap g p (s • v)))
      (Icc (0 : ℝ) 1) t =
      radialTransportAlternatingSection g p (derivWithin a (Icc (0 : ℝ) 1) t)
        (expMap g p (t • v)) := by
  let γ := fun s : ℝ => expMap g p (s • v)
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (γ t)
  let B := fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (radialMap g p (γ s) k)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hB : DifferentiableWithinAt ℝ B (Icc (0 : ℝ) 1) t :=
    radial_coord_differentiable g p hv k ht
  let C := ((LeviCivita g).alternating k).connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (0 : ℝ) 1) t
      ((NormedSpace.fromTangentSpace t).symm 1))
  have hz := radialTransportAlternatingSection_derivAlongWithin_radial g p hv (a t) ht
  simp only [CovariantDerivative.derivAlongWithin, ← radialMap_apply] at hz ⊢
  change e.symmL ℝ (γ t)
    (derivWithin (fun s => B s (a t)) (Icc (0 : ℝ) 1) t + C (B t (a t))) = 0 at hz
  change e.symmL ℝ (γ t)
    (derivWithin (fun s => B s (a s)) (Icc (0 : ℝ) 1) t + C (B t (a t))) =
      radialMap g p (γ t) k (derivWithin a (Icc (0 : ℝ) 1) t)
  rw [derivWithin_clm_apply hB (differentiableWithinAt_const (a t)),
    derivWithin_fun_const, Pi.zero_apply, map_zero, add_zero] at hz
  rw [derivWithin_clm_apply hB ha]
  rw [add_right_comm, map_add, hz, zero_add]
  exact e.symmL_continuousLinearMapAt he _

end DifferentialGeometry.Geometry.Riemannian.Variation
