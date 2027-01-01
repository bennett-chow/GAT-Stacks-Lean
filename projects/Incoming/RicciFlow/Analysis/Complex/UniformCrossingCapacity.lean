/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.MixedLogarithmicCapacity
import RicciFlow.Analysis.Complex.CoordinateNormalCrossingCapacity

/-! Uniform native capacity for finite coordinate-divisor unions and C0 metric families. -/
noncomputable section
open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.MixedLogCapacity
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

namespace DifferentialGeometry.ComplexDifferential.UniformCrossingCapacity

/-- Error of the EXISTING finite coordinate product cutoff against the SAME spatial bump. -/
def crossingError (n : ℕ) (s : Finset (Fin (n + 2))) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (x : Model (n + 2)) : ℝ :=
  crossingCut n s (localCut n r hr) k x - localCut n r hr x

/-- The actual inner part of the common regular domain, with no substituted measure. -/
def innerRegion (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (r : ℝ) : Set (regularSet n Ω s) :=
  {x | ‖(x : Model (n + 2))‖ < r / 2}

/-- Only the already defined complex unitary coordinate transposition is used. -/
def PermutationContract : Prop := ∀ (n : ℕ) (i : Fin (n + 2)) (x : Model (n + 2)),
  (∀ u : Fin (n + 2) → Model (n + 2) → ℝ,
    (∀ j, ContDiffAt ℝ ∞ (u j) (swapCoord n i x)) →
    MixedLogMass.density (fun j => u j ∘ swapCoord n i) x =
      MixedLogMass.density u (swapCoord n i x)) ∧
  (∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (f : Model (n + 2) → ℝ),
    (∀ j, ContDiffAt ℝ ∞ (v j) (swapCoord n i x)) →
    DifferentiableAt ℝ f (swapCoord n i x) →
    weightedEnergy (energyWeight (fun j => v j ∘ swapCoord n i))
      (f ∘ swapCoord n i) x =
      weightedEnergy (energyWeight v) f (swapCoord n i x))

/-- Actual finite-product capacity, uniform across all selected components and distinct factors.
No raw logarithmic energy or target mass premise occurs. -/
def MixedCrossingContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1/2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
    (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
    (∀ k, ContDiff ℝ ∞ (crossingCut n s (localCut n r hr) k) ∧
      HasCompactSupport (crossingCut n s (localCut n r hr) k) ∧
      tsupport (crossingCut n s (localCut n r hr) k) ⊆
        Metric.closedBall (0 : Model (n + 2)) r ∩
          (regularSet n Ω s : Set (Model (n + 2)))) ∧
    (∀ k x, 0 ≤ crossingCut n s (localCut n r hr) k x ∧
      crossingCut n s (localCut n r hr) k x ≤ localCut n r hr x) ∧
    (∀ K : Set (Model (n + 2)), IsCompact K →
      K ⊆ (regularSet n Ω s : Set (Model (n + 2))) →
      ∀ᶠ k in atTop, ∀ x ∈ K, crossingCut n s (localCut n r hr) k x = localCut n r hr x) ∧
    (∀ (u : Fin (n + 2) → Model (n + 2) → ℝ) (A : Fin (n + 2) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R u A →
      (∀ k, Integrable (fun x => crossingError n s r hr k x ^ 2 *
          MixedLogMass.density u x) volume ∧
        0 ≤ (∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) ∧
        (∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) ≤
          C / ((k : ℝ) + 1) * ∏ j, A j) ∧
      Tendsto (fun k => ∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x)
        atTop (𝓝 0)) ∧
    (∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (B : Fin (n + 1) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R v B →
      (∀ k, Integrable (weightedEnergy (energyWeight v) (crossingError n s r hr k)) volume ∧
        0 ≤ (∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x) ∧
        (∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x) ≤
          C / ((k : ℝ) + 1) * ∏ j, B j) ∧
      Tendsto (fun k => ∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x)
        atTop (𝓝 0))

/-- The SAME explicit product cuts give uniform first-order capacity for an actual family
of native metrics on the entire common coordinate-union complement. -/
def PhysicalFamilyContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1/2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
    (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (ι : Type) (v : ι → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
    (∀ a, ContDiffOn ℝ ∞ (v a) Ω) →
    (∀ a, IsPSHOn (v a) Ω) →
    (∀ a x, x ∈ Metric.closedBall 0 R → |v a x| ≤ A) →
  ∀ g : ι → LocalMetric (n + 1) (regularSet n Ω s),
    (∀ a, Hermitian (g a)) →
    (∀ a x, x ∈ (regularSet n Ω s : Set (Model (n + 2))) →
      fundamentalForm (g a) x = ddC (v a) x) →
    let U := regularSet n Ω s
    (∀ (a : ι) (k : ℕ),
      Integrable (fun x : U => crossingError n s r hr k x ^ 2) (physicalMeasure (g a)) ∧
      Integrable (fun x : U => physicalEnergy (g a) (crossingError n s r hr k) x)
        (physicalMeasure (g a)) ∧
      IntegrableOn (fun x : U => physicalEnergy (g a)
        (crossingCut n s (localCut n r hr) k) x) (innerRegion n Ω s r) (physicalMeasure (g a)) ∧
      (∫ x : U, crossingError n s r hr k x ^ 2 ∂physicalMeasure (g a)) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : U, physicalEnergy (g a) (crossingError n s r hr k) x
        ∂physicalMeasure (g a)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : U in innerRegion n Ω s r,
        physicalEnergy (g a) (crossingCut n s (localCut n r hr) k) x
        ∂physicalMeasure (g a)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ a : ι,
      (∫ x : U, crossingError n s r hr k x ^ 2 ∂physicalMeasure (g a)) < ε ∧
      (∫ x : U, physicalEnergy (g a) (crossingError n s r hr k) x
        ∂physicalMeasure (g a)) < ε ∧
      (∫ x : U in innerRegion n Ω s r,
        physicalEnergy (g a) (crossingCut n s (localCut n r hr) k) x
        ∂physicalMeasure (g a)) < ε)

/-- Entire native coordinate-union capacity family. -/
def FullContract : Prop := PermutationContract ∧ MixedCrossingContract ∧ PhysicalFamilyContract

end DifferentialGeometry.ComplexDifferential.UniformCrossingCapacity

namespace DifferentialGeometry.ComplexDifferential.UniformCrossingCapacity
open DifferentialGeometry.ComplexDifferential.MixedMass

private abbrev swapReal (n : ℕ) (i : Fin (n + 2)) :
    Model (n + 2) →L[ℝ] Model (n + 2) :=
  (swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem det_swapReal {n : ℕ} (i : Fin (n + 2)) :
    LinearMap.det (swapReal n i).toLinearMap = 1 := by
  let A := (swapCoord n i).toLinearEquiv.toLinearMap
  have hA : A.comp A = LinearMap.id := by
    ext x : 1
    exact swapCoord_involutive i x
  have hh : LinearMap.det A * LinearMap.det A = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det hA
  have hn := congrArg Complex.normSq hh
  simp only [map_mul, map_one] at hn
  have hsq : Complex.normSq (LinearMap.det A) = 1 := by
    nlinarith [Complex.normSq_nonneg (LinearMap.det A)]
  change LinearMap.det (A.restrictScalars ℝ) = 1
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact hsq

private theorem topCoeff_swap {n k : ℕ} (i : Fin (n + 2))
    (hk : k = 2 * ((n + 1) + 1)) (α : RealForm (n + 2) k) :
    topCoeff hk (α.compContinuousLinearMap (swapReal n i)) = topCoeff hk α := by
  classical
  have hd : Module.finrank ℝ (Model (n + 2)) = k := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  let b : Module.Basis (Fin k) ℝ (Model (n + 2)) :=
    (Module.finBasis ℝ (Model (n + 2))).reindex (finCongr hd)
  have he (v : Fin k → Model (n + 2)) : α v = α b * b.det v := by
    simpa using DFunLike.congr_fun (α.toAlternatingMap.eq_smul_basis_det b) v
  change α ((swapReal n i) ∘ realFrame (n + 1) k hk) = α (realFrame (n + 1) k hk)
  calc
    _ = α b * b.det ((swapReal n i).toLinearMap ∘ realFrame (n + 1) k hk) := he _
    _ = α b * b.det (realFrame (n + 1) k hk) := by
      rw [b.det_comp, det_swapReal, one_mul]
    _ = _ := (he _).symm

private theorem oneForm_pullback {n : ℕ} (p : Model (n + 2) →L[ℝ] ℝ)
    (i : Fin (n + 2)) :
    ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
        (p.comp (swapReal n i)) =
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1) p :
        RealForm (n + 2) 1).compContinuousLinearMap (swapReal n i) := by
  ext v
  rfl

private theorem dCMap_pullback {n : ℕ} (p : Model (n + 2) →L[ℝ] ℝ)
    (i : Fin (n + 2)) :
    dCMap (n + 2) (p.comp (swapReal n i)) =
      (dCMap (n + 2) p).compContinuousLinearMap (swapReal n i) := by
  ext v
  simp [dCMap, swapReal]

private theorem weightedPair_swap {n : ℕ} (T : RealForm (n + 2) (2 * (n + 1)))
    (p q : Model (n + 2) →L[ℝ] ℝ) (i : Fin (n + 2)) :
    weightedPair (T.compContinuousLinearMap (swapReal n i))
      (p.comp (swapReal n i)) (q.comp (swapReal n i)) = weightedPair T p q := by
  unfold weightedPair weightedTrace
  rw [oneForm_pullback, dCMap_pullback,
    ← DifferentialForm.wedge_product_compContinuousLinearMap,
    ← DifferentialForm.wedge_product_compContinuousLinearMap, topCoeff_swap]


private abbrev swapEquiv (n : ℕ) (i : Fin (n + 2)) :
    Model (n + 2) ≃L[ℝ] Model (n + 2) :=
  (swapCoord n i).toContinuousLinearEquiv.restrictScalars ℝ

private theorem dC_swap (n : ℕ) (i : Fin (n + 2)) (f : Model (n + 2) → ℝ)
    (x : Model (n + 2)) :
    dC (f ∘ swapCoord n i) x =
      (dC f (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  unfold dC
  rw [show fderiv ℝ (f ∘ swapCoord n i) x =
    (fderiv ℝ f (swapCoord n i x)).comp (swapReal n i) from
      (swapEquiv n i).comp_right_fderiv]
  exact dCMap_pullback _ _

/-- Actual coordinate covariance of the alternating Hessian, using only smoothness at the point. -/
theorem ddC_swap {n : ℕ} (i : Fin (n + 2)) {f : Model (n + 2) → ℝ}
    {x : Model (n + 2)} (hf : ContDiffAt ℝ ∞ f (swapCoord n i x)) :
    ddC (f ∘ swapCoord n i) x =
      (ddC f (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  have hA : ContDiffAt ℝ ∞ (swapCoord n i) x := (swapReal n i).contDiff.contDiffAt
  have hAf (y : Model (n + 2)) : fderiv ℝ (swapCoord n i) y = swapReal n i :=
    (swapReal n i).fderiv
  have he : dC (f ∘ swapCoord n i) = fun y =>
      (dC f (swapCoord n i y)).compContinuousLinearMap (fderiv ℝ (swapCoord n i) y) := by
    funext y
    rw [hAf]
    exact dC_swap n i f y
  have hd : DifferentiableAt ℝ (dC f) (swapCoord n i x) :=
    (dCMap (n + 2)).differentiableAt.comp _
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  rw [ddC_eq_extDeriv (hf.comp x hA), he, _root_.extDeriv_pullback hd hA (by simp),
    hAf, ← ddC_eq_extDeriv hf]

/-- The literal distinct mixed density is unchanged by a unitary coordinate transposition. -/
theorem density_swap {n : ℕ} (i : Fin (n + 2)) (u : Fin (n + 2) → Model (n + 2) → ℝ)
    (x : Model (n + 2)) (hu : ∀ j, ContDiffAt ℝ ∞ (u j) (swapCoord n i x)) :
    MixedLogMass.density (fun j => u j ∘ swapCoord n i) x =
      MixedLogMass.density u (swapCoord n i x) := by
  unfold MixedLogMass.density mixedMass mixedField
  simp_rw [ddC_swap i (hu _)]
  rw [← mixedWedge_comp, topCoeff_swap]

private theorem energyWeight_swap {n : ℕ} (i : Fin (n + 2))
    (v : Fin (n + 1) → Model (n + 2) → ℝ) (x : Model (n + 2))
    (hv : ∀ j, ContDiffAt ℝ ∞ (v j) (swapCoord n i x)) :
    energyWeight (fun j => v j ∘ swapCoord n i) x =
      (energyWeight v (swapCoord n i x)).compContinuousLinearMap (swapReal n i) := by
  unfold energyWeight mixedField
  simp_rw [ddC_swap i (hv _)]
  exact (mixedWedge_comp _ _).symm

/-- The same distinct-factor quadratic energy has the actual coordinate covariance law. -/
theorem energy_swap {n : ℕ} (i : Fin (n + 2))
    (v : Fin (n + 1) → Model (n + 2) → ℝ) (f : Model (n + 2) → ℝ)
    (x : Model (n + 2)) (hv : ∀ j, ContDiffAt ℝ ∞ (v j) (swapCoord n i x)) :
    weightedEnergy (energyWeight (fun j => v j ∘ swapCoord n i)) (f ∘ swapCoord n i) x =
      weightedEnergy (energyWeight v) f (swapCoord n i x) := by
  have hd : fderiv ℝ (f ∘ swapCoord n i) x =
      (fderiv ℝ f (swapCoord n i x)).comp (swapReal n i) :=
    (swapEquiv n i).comp_right_fderiv
  unfold weightedEnergy
  rw [hd, energyWeight_swap i v x hv, weightedPair_swap]

/-- The complete approved pointwise covariance interface. -/
theorem permutation : PermutationContract := by
  intro n i x
  exact ⟨fun u hu => density_swap i u x hu, fun v f hv _ => energy_swap i v f x hv⟩

private theorem ball_preimage_swap (n : ℕ) (i : Fin (n + 2)) (r : ℝ) :
    (swapCoord n i) ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

private theorem ball_measurePreserving_swap (n : ℕ) (i : Fin (n + 2)) (r : ℝ) :
    MeasurePreserving (swapCoord n i) (volume.restrict (Metric.ball 0 r))
      (volume.restrict (Metric.ball 0 r)) := by
  simpa only [ball_preimage_swap] using
    (swapCoord_measurePreserving i).restrict_preimage (s := Metric.ball 0 r) measurableSet_ball

private theorem pshFamily_swap {n m : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {R : ℝ} {u : Fin m → Model (n + 2) → ℝ} {A : Fin m → ℝ}
    (hu : PshFamily Ω R u A) (i : Fin (n + 2)) :
    PshFamily ((swapCoord n i) ⁻¹' Ω) R (fun j => u j ∘ swapCoord n i) A := by
  refine ⟨fun j => (hu.1 j).comp (swapReal n i).contDiff.contDiffOn (mapsTo_preimage _ _),
    ?_, hu.2.2.1, ?_⟩
  · intro j x hx w
    rw [ddC_swap i ((hu.1 j).contDiffAt (hΩ.mem_nhds hx)),
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have he : (swapReal n i) ∘ ![w, complexJ (n + 2) w] =
        ![swapCoord n i w, complexJ (n + 2) (swapCoord n i w)] := by
      ext k
      fin_cases k <;> simp [swapReal]
    rw [he]
    exact hu.2.1 j _ hx _
  · intro j x hx
    exact hu.2.2.2 j _ (by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx)

private theorem closedBall_preimage_subset {n : ℕ} {Ω : Set (Model (n + 2))} {R : ℝ}
    (hb : Metric.closedBall 0 R ⊆ Ω) (i : Fin (n + 2)) :
    Metric.closedBall 0 R ⊆ (swapCoord n i) ⁻¹' Ω := by
  intro x hx
  apply hb
  simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

private theorem transport_ball_mass {n : ℕ} {r R : ℝ} (hrR : r < R)
    {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω) (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ j, ContDiffOn ℝ ∞ (u j) Ω)
    (i : Fin (n + 2)) (w : Model (n + 2) → ℝ) (C : ℝ)
    (hi : IntegrableOn (fun x => w x * MixedLogMass.density (fun j => u j ∘ swapCoord n i) x)
      (Metric.ball 0 r) volume)
    (hbound : (∫ x in Metric.ball 0 r,
      w x * MixedLogMass.density (fun j => u j ∘ swapCoord n i) x) ≤ C) :
    IntegrableOn (fun x => w (swapCoord n i x) * MixedLogMass.density u x)
      (Metric.ball 0 r) volume ∧
    (∫ x in Metric.ball 0 r, w (swapCoord n i x) * MixedLogMass.density u x) ≤ C := by
  let f : Model (n + 2) → ℝ := fun x => w (swapCoord n i x) * MixedLogMass.density u x
  have he : (fun x => w x * MixedLogMass.density (fun j => u j ∘ swapCoord n i) x)
      =ᵐ[volume.restrict (Metric.ball 0 r)] f ∘ swapCoord n i := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxΩ : swapCoord n i x ∈ Ω := hb (by
      have hh := Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrR.le) hx)
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hh)
    rw [density_swap i u x (fun j => (hu j).contDiffAt (hΩ.mem_nhds hxΩ))]
    simp only [f, Function.comp_apply, swapCoord_involutive]
  have hp := ball_measurePreserving_swap n i r
  have hm := (swapCoord n i).toHomeomorph.measurableEmbedding
  refine ⟨(hp.integrable_comp_emb hm).mp (hi.congr he), ?_⟩
  calc
    (∫ x in Metric.ball 0 r, f x) = ∫ x in Metric.ball 0 r, (f ∘ swapCoord n i) x :=
      (hp.integral_comp hm f).symm
    _ = ∫ x in Metric.ball 0 r,
        w x * MixedLogMass.density (fun j => u j ∘ swapCoord n i) x := integral_congr_ae he.symm
    _ ≤ C := hbound

/-- Both singular and regularized ball masses have the same bound for every actual coordinate. -/
theorem coordinate_ball_mass {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} {A : Fin (n + 2) → ℝ}
    (hu : PshFamily Ω R u A) (i : Fin (n + 2)) :
    (IntegrableOn (fun x => CoordinateLog.rawLog n (swapCoord n i x) * MixedLogMass.density u x)
        (Metric.ball 0 r) volume ∧
      (∫ x in Metric.ball 0 r, CoordinateLog.rawLog n (swapCoord n i x) *
        MixedLogMass.density u x) ≤ MixedLogMass.bound n r R hr hR * ∏ j, A j) ∧
    (∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
      IntegrableOn (fun x => MixedLogMass.ell n ε (swapCoord n i x) * MixedLogMass.density u x)
        (Metric.ball 0 r) volume ∧
      (∫ x in Metric.ball 0 r, MixedLogMass.ell n ε (swapCoord n i x) *
        MixedLogMass.density u x) ≤ MixedLogMass.bound n r R hr hR * ∏ j, A j) := by
  have hs := pshFamily_swap hΩ hu i
  have h := (MixedLogMass.weighted_mass n r R hr hR hR1).2.2.2.2.2.2.2.2
    ((swapCoord n i) ⁻¹' Ω) (hΩ.preimage (swapCoord n i).continuous)
    (closedBall_preimage_subset hb i) (fun j => u j ∘ swapCoord n i) A
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  refine ⟨transport_ball_mass hR hΩ hb hu.1 i _ _ h.2.1 h.2.2.2.1, ?_⟩
  intro ε hε
  have he := h.2.2.2.2.1 ε hε
  exact transport_ball_mass hR hΩ hb hu.1 i _ _ he.1 he.2.2

private theorem coord_eq_swap (n : ℕ) (i : Fin (n + 2)) (x : Model (n + 2)) :
    coord n i x = DivisorNormal.coordinate n (swapCoord n i x) := by
  have h := coord_swapCoord (n := n) i (swapCoord n i x)
  simpa only [swapCoord_involutive] using h

private theorem logPotential_coord (n : ℕ) (i : Fin (n + 2)) (ε : ℝ) (x : Model (n + 2)) :
    logPotential (coord n i) (fun _ => 0) ε x = MixedLogMass.ell n ε (swapCoord n i x) := by
  simp only [logPotential, MixedLogMass.ell, weightedNorm, coord_eq_swap]

private theorem logLimit_coord (n : ℕ) (i : Fin (n + 2)) (x : Model (n + 2)) :
    logLimit (coord n i) (fun _ => 0) x = CoordinateLog.rawLog n (swapCoord n i x) := by
  simp only [logLimit, CoordinateLog.rawLog, weightedNorm, coord_eq_swap,
    neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq]

private def coordinateLogFactor (n : ℕ) (i : Fin (n + 2)) (ε : ℝ) : Model (n + 2) → ℝ :=
  fun x => Real.log (weightedNorm (coord n i) (fun _ => 0) x + ε)

private theorem ddC_coordinateLogFactor (n : ℕ) (i : Fin (n + 2)) (ε : ℝ)
    (x : Model (n + 2)) :
    ddC (coordinateLogFactor n i ε) x = regularizedCurvature (coord n i) (fun _ => 0) ε x := by
  change ddC (fun y => Real.log (weightedNorm (coord n i) (fun _ => 0) y + ε)) x = _
  simp [regularizedCurvature]

private theorem coordinateLogFactor_psh (n : ℕ) (i : Fin (n + 2)) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (coordinateLogFactor n i ε) ∧ IsPSHOn (coordinateLogFactor n i ε) univ := by
  refine ⟨contDiffOn_univ.mp (contDiffOn_log_weightedNorm_add
    (coord n i).contDiff.contDiffOn contDiffOn_const hε), ?_⟩
  intro x _ w
  rw [ddC_coordinateLogFactor]
  exact regularizedCurvature_nonneg isOpen_univ (coord n i).contDiff.contDiffOn
    contDiffOn_const hε (mem_univ x) w

private theorem coordinate_ell_bounds {n : ℕ} {R : ℝ} (hR : R ≤ 1 / 2)
    (i : Fin (n + 2)) (k : ℕ) {x : Model (n + 2)} (hx : x ∈ Metric.closedBall 0 R) :
    0 ≤ logPotential (coord n i) (fun _ => 0) (epsilon k) x ∧
      logPotential (coord n i) (fun _ => 0) (epsilon k) x ≤ 4 * ((k : ℝ) + 1) := by
  rw [logPotential_coord]
  exact ell_bounds hR k (by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx)

private theorem coordinateLogFactor_bound {n : ℕ} {R : ℝ} (hR : R ≤ 1 / 2)
    (i : Fin (n + 2)) (k : ℕ) {x : Model (n + 2)} (hx : x ∈ Metric.closedBall 0 R) :
    |coordinateLogFactor n i (epsilon k) x| ≤ 4 * ((k : ℝ) + 1) := by
  have h := coordinate_ell_bounds hR i k hx
  have he : coordinateLogFactor n i (epsilon k) x =
      -logPotential (coord n i) (fun _ => 0) (epsilon k) x := by
    simp only [coordinateLogFactor, logPotential, neg_neg]
  rw [he, abs_neg, abs_of_nonneg h.1]
  exact h.2

private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall 0 R ⊆ Ω) :
    tsupport (localCut n r hr : Model (n + 2) → ℝ) ⊆ Ω := by
  rw [(localCut n r hr).tsupport_eq]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

private theorem coordinate_positive_spike_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ} {A : Fin (n + 1) → ℝ}
    (hu : PshFamily Ω R u A) (i : Fin (n + 2)) (k : ℕ) :
    Integrable (ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coord n i) (fun _ => 0) (epsilon k)) volume ∧
    0 ≤ (∫ x, ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coord n i) (fun _ => 0) (epsilon k) x) ∧
    (∫ x, ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coord n i) (fun _ => 0) (epsilon k) x) ≤
      (4 * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2) *
        ((k : ℝ) + 1) * ∏ i, A i := by
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  let χ := localCut n r hr
  let T := energyWeight u
  let f := coordinateLogFactor n i (epsilon k)
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons f u
  let A' : Fin (n + 2) → ℝ := Fin.cons (4 * ((k : ℝ) + 1)) A
  have he := epsilon_mem_Ioc k
  have hfs := coordinateLogFactor_psh n i he.1
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases hfs.1.contDiffOn (fun i => hu.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => hfs.2 x (mem_univ x)) (fun i => hu.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases
    (by change 0 ≤ 4 * ((k : ℝ) + 1); positivity) (fun i => hu.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i :=
    Fin.cases (fun _ hx => coordinateLogFactor_bound hR1 i k hx) (fun i => hu.2.2.2 i)
  have hmass0 := (coordinate_ball_mass (hr.trans hrs) hsR hR1 hΩ hb
    (u := w) (A := A') ⟨hws,hwp,hA',hwB⟩ i).2 (epsilon k) he
  have hmass : IntegrableOn (fun x => logPotential (coord n i) (fun _ => 0) (epsilon k) x *
      MixedLogMass.density w x) (Metric.ball 0 s) volume ∧
      (∫ x in Metric.ball 0 s, logPotential (coord n i) (fun _ => 0) (epsilon k) x *
        MixedLogMass.density w x) ≤ MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ j, A' j := by
    simpa only [logPotential_coord] using hmass0
  have hgreen := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coord n i).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) he.1
  let P := ClosedForm.positiveMass T χ (coord n i) (fun _ => 0) (epsilon k)
  have hi : Integrable P := hgreen.2.2.1
  have hs : tsupport (χ : Model (n + 2) → ℝ) ⊆ Metric.ball 0 s := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hrs
  have hzero (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) : P x = 0 := by
    have hxχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
    simp only [P, ClosedForm.positiveMass, hxχ, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hpn : ∀ x, 0 ≤ P x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 s
    · have hxΩ := hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx))
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hgreen.1 x hxΩ)
    · rw [hzero x hx]
  refine ⟨hi, integral_nonneg hpn, ?_⟩
  have hdom : ∀ x ∈ Metric.ball 0 s, P x ≤
      logPotential (coord n i) (fun _ => 0) (epsilon k) x * MixedLogMass.density w x := by
    intro x hx
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)
    have hℓ := (coordinate_ell_bounds hR1 i k hxR).1
    have htr := hgreen.1 x (hb hxR)
    have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [χ.nonneg (x := x), χ.le_one (x := x)]
    have hd : MixedLogMass.density w x =
        weightedTrace (T x) (regularizedCurvature (coord n i) (fun _ => 0) (epsilon k) x) := by
      rw [show w = Fin.cons f u from rfl, density_cons_eq_trace, ddC_coordinateLogFactor]
    rw [hd]
    change χ x ^ 2 * |logPotential (coord n i) (fun _ => 0) (epsilon k) x| * _ ≤ _
    rw [abs_of_nonneg hℓ]
    nlinarith [mul_nonneg hℓ htr]
  calc
    (∫ x, P x) = ∫ x in Metric.ball 0 s, P x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ x in Metric.ball 0 s, logPotential (coord n i) (fun _ => 0) (epsilon k) x *
        MixedLogMass.density w x :=
      setIntegral_mono_on hi.integrableOn hmass.1 measurableSet_ball hdom
    _ ≤ MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ i, A' i := hmass.2
    _ = _ := by simp only [A', Fin.prod_cons]; ring


private theorem quadratic_ddC {d : ℕ} (x : Model d) :
    ddC (fun y : Model d => ‖y‖ ^ 2) x = (2 : ℝ) • omega d := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, omega, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ddC_apply, ddC_apply, fderiv_norm_sq]
  have hh (y : Model d) : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) y =
      2 • innerSL ℝ := (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh x, hh 0]
  simp only [smul_eq_mul]
  ring

private theorem quadratic_psh (d : ℕ) : IsPSHOn (fun y : Model d => ‖y‖ ^ 2) univ := by
  intro x _ w
  rw [ddC_norm_sq]
  positivity


private theorem coordinate_cutoff_mass_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {D : ℝ} (hD : 0 < D)
    (hbound : ∀ (T : RealForm (n + 2) (2 * (n + 1))), PositiveWeight T → ∀ x,
      weightedPair T (fderiv ℝ (localCut n r hr) x) (fderiv ℝ (localCut n r hr) x) ≤
        D * weightedTrace T (omega (n + 2)))
    {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω) (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ} {A : Fin (n + 1) → ℝ}
    (hu : PshFamily Ω R u A) (i : Fin (n + 2)) (k : ℕ) :
    Integrable (ClosedForm.cutoffMass (energyWeight u) (localCut n r hr)
      (coord n i) (fun _ => 0) (epsilon k)) volume ∧
    (∫ x, ClosedForm.cutoffMass (energyWeight u) (localCut n r hr)
      (coord n i) (fun _ => 0) (epsilon k) x) ≤
      (4 * D * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2) *
        ((k : ℝ) + 1) * ∏ i, A i := by
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  let χ := localCut n r hr
  let T := energyWeight u
  let q : Model (n + 2) → ℝ := fun x => ‖x‖ ^ 2
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons q u
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  have he := epsilon_mem_Ioc k
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hu.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hu.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hu.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hu.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hmass := (coordinate_ball_mass (hr.trans hrs) hsR hR1 hΩ hb
    (u := w) (A := A') ⟨hws, hwp, hA', hwB⟩ i).2 (epsilon k) he
  have hgreen := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coord n i).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) he.1
  let F := ClosedForm.cutoffMass T χ (coord n i) (fun _ => 0) (epsilon k)
  have hi : Integrable F := hgreen.2.2.2.2.1
  have hs : tsupport (χ : Model (n + 2) → ℝ) ⊆ Metric.ball 0 s := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hrs
  have hzero (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) : F x = 0 := by
    have hd := fderiv_of_notMem_tsupport ℝ (fun hy => hx (hs hy))
    simp only [F, ClosedForm.cutoffMass, weightedEnergy, hd, weightedPair_zero_left, mul_zero]
  let c : ℝ := 4 * ((k : ℝ) + 1) * D
  have hdom : ∀ x ∈ Metric.ball 0 s, F x ≤
      c * (logPotential (coord n i) (fun _ => 0) (epsilon k) x * MixedLogMass.density w x) := by
    intro x hx
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)
    have hp := energyWeight_positive hΩ hu.1 hu.2.1 (hb hxR)
    have hℓ := coordinate_ell_bounds hR1 i k hxR
    have htr : 0 ≤ weightedTrace (T x) (omega (n + 2)) :=
      hp.2 _ (omega_comp_complexJ _) (fun v => by rw [omega_diagonal]; positivity)
    have hE : 0 ≤ weightedEnergy T χ x := weightedPair_nonneg hp _
    have hEb : weightedEnergy T χ x ≤ D * weightedTrace (T x) (omega (n + 2)) :=
      hbound (T x) hp x
    have hd : MixedLogMass.density w x = 2 * weightedTrace (T x) (omega (n + 2)) := by
      rw [show w = Fin.cons q u from rfl, density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
    have htrd : weightedTrace (T x) (omega (n + 2)) ≤ MixedLogMass.density w x := by
      rw [hd]; linarith
    have hsq : logPotential (coord n i) (fun _ => 0) (epsilon k) x ^ 2 ≤
        4 * ((k : ℝ) + 1) * logPotential (coord n i) (fun _ => 0) (epsilon k) x := by
      nlinarith [hℓ.1, hℓ.2]
    change logPotential (coord n i) (fun _ => 0) (epsilon k) x ^ 2 * weightedEnergy T χ x ≤ _
    calc
      _ ≤ (4 * ((k : ℝ) + 1) * logPotential (coord n i) (fun _ => 0) (epsilon k) x) *
          weightedEnergy T χ x := mul_le_mul_of_nonneg_right hsq hE
      _ ≤ (4 * ((k : ℝ) + 1) * logPotential (coord n i) (fun _ => 0) (epsilon k) x) *
          (D * weightedTrace (T x) (omega (n + 2))) :=
        mul_le_mul_of_nonneg_left hEb (mul_nonneg (by positivity) hℓ.1)
      _ ≤ (4 * ((k : ℝ) + 1) * logPotential (coord n i) (fun _ => 0) (epsilon k) x) *
          (D * MixedLogMass.density w x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrd hD.le)
          (mul_nonneg (by positivity) hℓ.1)
      _ = _ := by dsimp [c]; ring
  refine ⟨hi, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 s, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ x in Metric.ball 0 s, c * (logPotential (coord n i) (fun _ => 0) (epsilon k) x *
        MixedLogMass.density w x) :=
      setIntegral_mono_on hi.integrableOn (hmass.1.const_mul c) measurableSet_ball hdom
    _ = c * ∫ x in Metric.ball 0 s, logPotential (coord n i) (fun _ => 0) (epsilon k) x *
        MixedLogMass.density w x := integral_const_mul _ _
    _ ≤ c * (MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ i, A' i) :=
      mul_le_mul_of_nonneg_left hmass.2 (by dsimp [c]; positivity)
    _ = _ := by simp only [A', Fin.prod_cons, one_mul]; dsimp [c]; ring

/-- A single geometry-dependent constant controls all coordinate logarithmic gradients,
with the original spatial bump, before choosing the psh family. -/
theorem coordinate_log_energy (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Model (n + 2))), IsOpen Ω →
      Metric.closedBall 0 R ⊆ Ω →
      ∀ (u : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily Ω R u A → ∀ (i : Fin (n + 2)) (k : ℕ),
      Integrable (fun x => localCut n r hr x ^ 2 * weightedEnergy (energyWeight u)
        (logPotential (coord n i) (fun _ => 0) (epsilon k)) x) volume ∧
      (∫ x, localCut n r hr x ^ 2 * weightedEnergy (energyWeight u)
        (logPotential (coord n i) (fun _ => 0) (epsilon k)) x) ≤
        C * ((k : ℝ) + 1) * ∏ j, A j := by
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound (localCut n r hr).contDiff
    (localCut n r hr).hasCompactSupport
  let B := MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hB : 0 < B := MixedLogMass.bound_pos _ _ _ hR1
  refine ⟨20 * B * (1 + D), by positivity, ?_⟩
  intro Ω hΩ hb u A hu i k
  have hp := coordinate_positive_spike_bound hr hR hR1 hΩ hb hu i k
  have hc := coordinate_cutoff_mass_bound hr hR hR1 hD hDb hΩ hb hu i k
  let χ := localCut n r hr
  have hG := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coord n i).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) (epsilon_mem_Ioc k).1
  have hz : ClosedForm.curvatureMass (energyWeight u) χ (coord n i)
      (fun _ => 0) (epsilon k) = 0 := by
    ext x
    simp [ClosedForm.curvatureMass, weightedTrace, topCoeff, ← wedge_productL_apply]
  have hE := hG.2.2.2.2.2.2.2.2.2
  rw [hz] at hE
  simp only [Pi.zero_apply, integral_zero, add_zero] at hE
  have hprod : 0 ≤ ∏ j, A j := Finset.prod_nonneg (fun j _ => hu.2.2.1 j)
  have hp' := hp.2.2
  change _ ≤ 4 * B * ((k : ℝ) + 1) * ∏ j, A j at hp'
  have hc' := hc.2
  change _ ≤ 4 * D * B * ((k : ℝ) + 1) * ∏ j, A j at hc'
  refine ⟨hG.2.1, ?_⟩
  dsimp only [χ] at hE ⊢
  nlinarith

private theorem coordinate_fderiv_log_regularized {n : ℕ} (i : Fin (n + 2)) {ε : ℝ} (hε : 0 < ε)
    {x : Model (n + 2)} (hx : coord n i x ≠ 0) :
    fderiv ℝ ((logLimit (coord n i) (fun _ => 0))) x =
      ((weightedNorm (coord n i) (fun _ => 0) x + ε) /
        weightedNorm (coord n i) (fun _ => 0) x) •
          fderiv ℝ ((logPotential (coord n i) (fun _ => 0) ε)) x := by
  let s := weightedNorm (coord n i) (fun _ => 0)
  have hs : 0 < s x := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hd := (((contDiffOn_weightedNorm (coord n i).contDiff.contDiffOn
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) univ)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt s (fderiv ℝ s x) x at hd
  have hraw : fderiv ℝ ((logLimit (coord n i) (fun _ => 0))) x = -(s x)⁻¹ • fderiv ℝ s x := by
    change fderiv ℝ (fun y => -Real.log (s y)) x = _
    convert ((hd.log hs.ne').neg).fderiv using 1
    rw [neg_smul]
  have hreg : fderiv ℝ ((logPotential (coord n i) (fun _ => 0) ε)) x =
      -(s x + ε)⁻¹ • fderiv ℝ s x := by
    change fderiv ℝ (fun y => -Real.log (s y + ε)) x = _
    convert (((hd.add_const ε).log (add_pos hs hε).ne').neg).fderiv using 1
    rw [neg_smul]
  rw [hraw, hreg, smul_smul]
  congr 1
  change -(s x)⁻¹ = ((s x + ε) / s x) * -(s x + ε)⁻¹
  field_simp [hs.ne', (add_pos hs hε).ne']

private theorem coordinate_profile_deriv_energy {n : ℕ} (i : Fin (n + 2))
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    {x : Model (n + 2)} (hT : PositiveWeight (T x)) (hx : coord n i x ≠ 0) (k : ℕ) :
    deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) ^ 2 *
        weightedEnergy T ((logLimit (coord n i) (fun _ => 0))) x ≤
      4 * Analysis.CutoffProfile.derivBound ^ 2 *
        weightedEnergy T ((logPotential (coord n i) (fun _ => 0) (epsilon k))) x := by
  let t : ℝ := (k : ℝ) + 1
  let s := weightedNorm (coord n i) (fun _ => 0) x
  let q := (s + epsilon k) / s
  let D := deriv Analysis.CutoffProfile.value ((logLimit (coord n i) (fun _ => 0)) x / t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < s := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hE : 0 ≤ weightedEnergy T ((logPotential (coord n i) (fun _ => 0) (epsilon k))) x :=
    weightedPair_nonneg hT _
  by_cases hD : D = 0
  · change D ^ 2 * _ ≤ _
    rw [hD, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hl : (logLimit (coord n i) (fun _ => 0)) x / t < 2 := by
    by_contra h
    exact hD (Analysis.CutoffProfile.deriv_zero_of_ge (not_lt.mp h))
  have hlog : Real.log s = -(logLimit (coord n i) (fun _ => 0)) x := by
    simp only [logLimit, neg_neg, s]
  have hεs : epsilon k ≤ s := by
    calc
      epsilon k = Real.exp (-4 * t) := rfl
      _ ≤ Real.exp (Real.log s) := by
        apply Real.exp_le_exp.mpr
        rw [hlog]
        have hlt := (div_lt_iff₀ ht).mp hl
        linarith
      _ = s := Real.exp_log hs
  have hq0 : 0 ≤ q := div_nonneg (add_pos hs (epsilon_mem_Ioc k).1).le hs.le
  have hq2 : q ≤ 2 := (div_le_iff₀ hs).mpr (by linarith)
  have hq : q ^ 2 ≤ 4 := by nlinarith
  have hDb : D ^ 2 ≤ Analysis.CutoffProfile.derivBound ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using
      Analysis.CutoffProfile.abs_deriv_le_derivBound ((logLimit (coord n i) (fun _ => 0)) x / t)
  have heq : weightedEnergy T ((logLimit (coord n i) (fun _ => 0))) x =
      q ^ 2 * weightedEnergy T ((logPotential (coord n i) (fun _ => 0) (epsilon k))) x := by
    unfold weightedEnergy
    rw [coordinate_fderiv_log_regularized i (epsilon_mem_Ioc k).1 hx,
      weightedPair_smul_left, weightedPair_smul_right]
    dsimp only [q, s]
    ring
  change D ^ 2 * _ ≤ _
  rw [heq]
  have hmul := mul_le_mul hDb hq (sq_nonneg q) (sq_nonneg Analysis.CutoffProfile.derivBound)
  have := mul_le_mul_of_nonneg_right hmul hE
  nlinarith only [this]

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right


private theorem field_eval_continuousOn {d k : ℕ} {Ω : Set (Model d)}
    {F : Model d → RealForm d k} (hF : ContinuousOn F Ω) (b : Fin k → Model d) :
    ContinuousOn (fun x => F x b) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model d) ℝ b).continuous.comp_continuousOn hF

private theorem mixed_ddC_contDiffOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContDiffOn ℝ ∞ (mixedField (fun i => ddC (u i))) Ω :=
  contDiffOn_mixedField (fun i => contDiffOn_ddC hΩ (hu i))

private theorem density_continuousOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContinuousOn (MixedLogMass.density u) Ω := by
  have hc := field_eval_continuousOn (mixed_ddC_contDiffOn hΩ hu).continuousOn
    (realFrame (n + 1) (2 * (n + 2)) rfl)
  exact hc

private theorem density_nonneg {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (hp : ∀ i, IsPSHOn (u i) Ω) {x : Model (n + 2)} (hx : x ∈ Ω) :
    0 ≤ MixedLogMass.density u x :=
  mixed_top_nonneg (n + 1) (fun i => ddC (u i) x)
    (fun i => ⟨MixedLocalMass.ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)),
      hp i x hx⟩)

private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem weightedEnergy_tsupport_subset {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (u : Model (n + 1) → ℝ) :
    tsupport (weightedEnergy T u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp [weightedEnergy, hd])

private theorem compact_weighted_energy_integrable {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) {u : Model (n + 1) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (weightedEnergy T u) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω :=
    (hu.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hcont : ContinuousOn (weightedEnergy T u) Ω :=
    (contDiffOn_weightedPair hT hd hd).continuousOn
  have hsub := weightedEnergy_tsupport_subset T u
  exact (local_continuous_of_tsupport hΩ hcont (hsub.trans hs)).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsub)


private theorem coordinate_raw_nonneg {n : ℕ} (i : Fin (n + 2)) {x : Model (n + 2)}
    (hx : ‖x‖ ≤ 1) : 0 ≤ logLimit (coord n i) (fun _ => 0) x := by
  have hz : ‖coord n i x‖ ≤ 1 := (PiLp.norm_apply_le x i).trans hx
  simp only [logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul,
    Complex.normSq_eq_norm_sq]
  apply neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) ?_)
  nlinarith [norm_nonneg (coord n i x)]

private theorem ae_coord_ne_zero (n : ℕ) (i : Fin (n + 2)) :
    ∀ᵐ x : Model (n + 2), coord n i x ≠ 0 := by
  apply ae_iff.mpr
  have hh := (swapCoord_measurePreserving i).preimage_null (CoordinateLog.coordinate_zero_null n)
  simpa only [Set.preimage_ofPred_eq, ← coord_eq_swap, not_not] using hh

private theorem crossingError_tsupport (n : ℕ) (s : Finset (Fin (n + 2)))
    (r : ℝ) (hr : 0 < r) (k : ℕ) :
    tsupport (crossingError n s r hr k) ⊆ tsupport (localCut n r hr : Model (n + 2) → ℝ) := by
  have he : crossingError n s r hr k = fun x => localCut n r hr x *
      ((∏ i ∈ s, Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) - 1) := by
    ext x
    simp only [crossingError, crossingCut]
    ring
  rw [he]
  exact tsupport_mul_subset_left

/-- The error is smooth and compact even though its support meets the divisor. -/
theorem crossingError_smooth_compact (n : ℕ) (s : Finset (Fin (n + 2)))
    (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ContDiff ℝ ∞ (crossingError n s r hr k) ∧ HasCompactSupport (crossingError n s r hr k) :=
  ⟨(crossingCut_contDiff s (localCut n r hr).contDiff k).sub (localCut n r hr).contDiff,
    (localCut n r hr).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (crossingError_tsupport n s r hr k)⟩

private theorem product_profile_tail {n : ℕ} (s : Finset (Fin (n + 2))) (k : ℕ)
    {x : Model (n + 2)} (hx : ∀ i, coord n i x ≠ 0)
    (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x) :
    ((∏ i ∈ s, Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) - 1)^2 ≤
      (∑ i, logLimit (coord n i) (fun _ => 0) x) / ((k : ℝ) + 1) := by
  classical
  have ht : 0 < (k : ℝ) + 1 := by positivity
  have hsum : 0 ≤ ∑ i, logLimit (coord n i) (fun _ => 0) x :=
    Finset.sum_nonneg (fun i _ => hn i)
  by_cases hh : ∀ i ∈ s, logLimit (coord n i) (fun _ => 0) x ≤ (k : ℝ) + 1
  · have hp : ∀ i ∈ s,
        Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x = 1 := by
      intro i hi
      simp only [Semipositive.divisorProfile, ite_eq_right (hx i)]
      exact Analysis.CutoffProfile.one_of_le_one ((div_le_iff₀ ht).mpr (by simpa using hh i hi))
    rw [Finset.prod_eq_one hp, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg hsum ht.le
  · push Not at hh
    obtain ⟨i, _, hi⟩ := hh
    have hp0 : 0 ≤ ∏ i ∈ s,
        Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x :=
      Finset.prod_nonneg (fun _ _ => (Semipositive.divisorProfile_mem_Icc _ _ _ _).1)
    have hp1 : (∏ i ∈ s,
        Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (Semipositive.divisorProfile_mem_Icc _ _ _ _).1)
        (fun _ _ => (Semipositive.divisorProfile_mem_Icc _ _ _ _).2)
    have hb : ((∏ i ∈ s,
        Semipositive.divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) - 1)^2 ≤ 1 := by
      nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
    have hle : logLimit (coord n i) (fun _ => 0) x ≤
        ∑ j, logLimit (coord n j) (fun _ => 0) x :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    exact hb.trans ((le_div_iff₀ ht).mpr (by linarith))

private theorem crossingError_tail {n : ℕ} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) (k : ℕ) {x : Model (n + 2)}
    (hx : ∀ i, coord n i x ≠ 0) (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x) :
    crossingError n s r hr k x ^ 2 ≤
      (∑ i, logLimit (coord n i) (fun _ => 0) x) / ((k : ℝ) + 1) := by
  have hχ : (localCut n r hr x)^2 ≤ 1 := by
    nlinarith [(localCut n r hr).nonneg (x := x), (localCut n r hr).le_one (x := x)]
  have h := product_profile_tail s k hx hn
  calc
    _ = localCut n r hr x ^ 2 *
        ((∏ i ∈ s, Semipositive.divisorProfile (coord n i) (fun _ => 0)
          ((k : ℝ) + 1) x) - 1)^2 := by dsimp [crossingError, crossingCut]; ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
    _ ≤ _ := by simpa using h

/-- Uniform mass recovery for the actual product of profiles, including the empty product. -/
theorem crossing_mass_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hb : Metric.closedBall 0 R ⊆ Ω) (s : Finset (Fin (n + 2)))
    {u : Fin (n + 2) → Model (n + 2) → ℝ} {A : Fin (n + 2) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (fun x => crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) volume ∧
    0 ≤ (∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) ∧
    (∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) ≤
      ((n + 2 : ℕ) : ℝ) * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 /
        ((k : ℝ) + 1) * ∏ i, A i := by
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  let t : ℝ := (k : ℝ) + 1
  let F := fun x => crossingError n s r hr k x ^ 2 * MixedLogMass.density u x
  let H := fun i x => logLimit (coord n i) (fun _ => 0) x * MixedLogMass.density u x
  have hm (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
      (∫ x in Metric.ball 0 q, H i x) ≤ B * ∏ j, A j := by
    simpa only [H, logLimit_coord] using (coordinate_ball_mass
      (hr.trans hrq) hqR hR1 hΩ hb hu i).1
  have her := crossingError_smooth_compact n s r hr k
  have hsub := (crossingError_tsupport n s r hr k).trans (localCut_subset hr hR hb)
  have hi : Integrable F := by
    simpa only [F, pow_two, Pi.mul_apply] using
      compact_mul_integrable hΩ (her.1.continuous.mul her.1.continuous)
        (her.2.mul_right (f' := crossingError n s r hr k))
        (tsupport_mul_subset_left.trans hsub) (density_continuousOn hΩ hu.1)
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (crossingError n s r hr k) := by
      intro h
      have hh := crossingError_tsupport n s r hr k h
      rw [(localCut n r hr).tsupport_eq] at hh
      exact hx (Metric.closedBall_subset_ball hrq hh)
    simp only [F, image_eq_zero_of_notMem_tsupport hxe, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hn : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 q
    · exact mul_nonneg (sq_nonneg _) (density_nonneg hΩ hu.1 hu.2.1
        (hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx))))
    · rw [hz x hx]
  have hsumI : IntegrableOn (fun x => ∑ i, H i x) (Metric.ball 0 q) volume :=
    integrable_finsetSum _ (fun i _ => (hm i).1)
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 q)] (fun x => (1 / t) * ∑ i, H i x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.mpr (ae_coord_ne_zero n))] with x hx hx0
    have hxR := Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)
    have hnorm : ‖x‖ ≤ 1 := by
      have hh : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
      linarith
    have he := mul_le_mul_of_nonneg_right
      (crossingError_tail s hr k hx0 (fun i => coordinate_raw_nonneg i hnorm))
      (density_nonneg hΩ hu.1 hu.2.1 (hb hxR))
    convert he using 1
    simp only [H, ← Finset.sum_mul]
    dsimp [t]
    ring
  refine ⟨hi, integral_nonneg hn, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 q, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 q, (1 / t) * ∑ i, H i x :=
      integral_mono_ae hi.integrableOn (hsumI.const_mul _) hdom
    _ = (1 / t) * ∑ i, ∫ x in Metric.ball 0 q, H i x := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hm i).1)]
    _ ≤ (1 / t) * ∑ _i : Fin (n + 2), B * ∏ j, A j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hm i).2)) (by dsimp [t]; positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp [t, B, q]; ring


open DifferentialGeometry.ComplexDifferential.Semipositive

private theorem contDiffOn_coordinate_log {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 2))} (i : Fin (n + 2))
    (hn : ∀ x ∈ (U : Set (Model (n + 2))), coord n i x ≠ 0) :
    ContDiffOn ℝ ∞ (logLimit (coord n i) (fun _ => 0)) U :=
  ((contDiffOn_weightedNorm (coord n i).contDiff.contDiffOn contDiffOn_const).log
    (fun x hx => mt (weightedNorm_eq_zero (coord n i) (fun _ => 0) x).mp (hn x hx))).neg


private theorem weightedPair_finset_left {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) (q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) q = ∑ i ∈ s, weightedPair T (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_left, ih]

private theorem weightedPair_finset_right {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : Model (n + 1) →L[ℝ] ℝ) (q : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p (∑ i ∈ s, q i) = ∑ i ∈ s, weightedPair T p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_right, ih]

private theorem weightedPair_abs_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    |weightedPair T p q| ≤ (weightedPair T p p + weightedPair T q q) / 2 := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  have hp := weightedPair_nonneg hT (p + q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weightedPair_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) (∑ i ∈ s, p i) ≤
      (s.card : ℝ) * ∑ i ∈ s, weightedPair T (p i) (p i) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, weightedPair T (p i) (p j) := by
      rw [weightedPair_finset_left]
      simp_rw [weightedPair_finset_right]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (weightedPair T (p i) (p i) + weightedPair T (p j) (p j)) / 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (weightedPair_abs_bound hT (p i) (p j))
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring


private theorem profile_hasFDerivAt {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 2))} (i : Fin (n + 2))
    (hn : ∀ y ∈ (U : Set (Model (n + 2))), coord n i y ≠ 0) (k : ℕ) (x : U) :
    HasFDerivAt (divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1))
      ((deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x) (x : Model (n + 2)) := by
  have hℓ := contDiffOn_coordinate_log i hn
  have hd := ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
    (by simp)).hasFDerivAt
  have hdiv : HasFDerivAt
      (fun y => logLimit (coord n i) (fun _ => 0) y / ((k : ℝ) + 1))
      ((1 / ((k : ℝ) + 1)) • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
      (x : Model (n + 2)) := by
    convert hd.const_smul (1 / ((k : ℝ) + 1)) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have h := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1))).hasDerivAt.comp_hasFDerivAt
      (x : Model (n + 2)) hdiv
  have he : divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) =ᶠ[𝓝 (x : Model (n + 2))]
      (fun y => Analysis.CutoffProfile.value
        (logLimit (coord n i) (fun _ => 0) y / ((k : ℝ) + 1))) := by
    filter_upwards [(coord n i).continuous.continuousAt.eventually_ne (hn x x.property)]
      with y hy
    simp only [divisorProfile, ite_eq_right hy]
  apply (h.congr_of_eventuallyEq he).congr_fderiv
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_crossingCut_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) (x : regularSet n Ω s) :
    fderiv ℝ (fun y => crossingCut n s χ k y - χ y) x =
      ((∏ i ∈ s, divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x) - 1) •
        fderiv ℝ χ x +
      ∑ i ∈ s, (χ x * (∏ j ∈ s.erase i,
        divisorProfile (coord n j) (fun _ => 0) ((k : ℝ) + 1) x) *
        deriv Analysis.CutoffProfile.value
          (logLimit (coord n i) (fun _ => 0) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  have h (i) (hi : i ∈ s) := profile_hasFDerivAt i
    (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi) k x
  have hp := HasFDerivAt.finsetProd h
  have hc := (hχ.differentiable (by simp) (x : Model (n + 2))).hasFDerivAt
  have hd := ((hc.mul hp).sub hc).fderiv
  change fderiv ℝ (fun y => crossingCut n s χ k y - χ y) x = _ at hd
  rw [hd]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [add_sub_assoc, add_comm]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring


private theorem weightedPair_add_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p₀ : Model (n + 1) →L[ℝ] ℝ)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p₀ + ∑ i ∈ s, p i) (p₀ + ∑ i ∈ s, p i) ≤
      ((s.card : ℝ) + 1) *
        (weightedPair T p₀ p₀ + ∑ i ∈ s, weightedPair T (p i) (p i)) := by
  simpa only [Finset.sum_insertNone, Option.elim_none, Option.elim_some,
    Finset.card_insertNone, Nat.cast_add, Nat.cast_one] using
    weightedPair_finset_bound hT s.insertNone (fun i => i.elim p₀ p)

/-- The full product derivative is dominated by regularized energies only on the
actual transition bands; no untruncated logarithmic energy is assumed. -/
theorem crossing_energy_pointwise {n : ℕ} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) (k : ℕ)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hp : PositiveWeight (T x)) (hx : ∀ i, coord n i x ≠ 0)
    (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x) :
    weightedEnergy T (crossingError n s r hr k) x ≤
      ((s.card : ℝ) + 1) *
        ((1 / ((k : ℝ) + 1)) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) *
          weightedEnergy T (localCut n r hr) x) +
        (4 * Analysis.CutoffProfile.derivBound ^ 2 / ((k : ℝ) + 1) ^ 2) *
          ∑ i, localCut n r hr x ^ 2 * weightedEnergy T
            (logPotential (coord n i) (fun _ => 0) (epsilon k)) x) := by
  classical
  let χ := localCut n r hr
  let t : ℝ := (k : ℝ) + 1
  let q i := divisorProfile (coord n i) (fun _ => 0) t x
  let a := (∏ i ∈ s, q i) - 1
  let b i := χ x * (∏ j ∈ s.erase i, q j) *
    deriv Analysis.CutoffProfile.value (logLimit (coord n i) (fun _ => 0) x / t) / t
  let G i := χ x ^ 2 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon k)) x
  let c : ℝ := 4 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hG i : 0 ≤ G i := mul_nonneg (sq_nonneg _) (weightedPair_nonneg hp _)
  have ha : a ^ 2 * weightedEnergy T χ x ≤
      ((∑ i, logLimit (coord n i) (fun _ => 0) x) / t) * weightedEnergy T χ x :=
    mul_le_mul_of_nonneg_right (product_profile_tail s k hx hn) (weightedPair_nonneg hp _)
  have hb (i : Fin (n + 2)) : b i ^ 2 *
      weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x ≤ c * G i := by
    have hq0 : 0 ≤ ∏ j ∈ s.erase i, q j :=
      Finset.prod_nonneg (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
    have hq1 : (∏ j ∈ s.erase i, q j) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
        (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).2)
    have hq2 : (∏ j ∈ s.erase i, q j)^2 ≤ 1 := by nlinarith
    have hderiv := mul_le_mul_of_nonneg_left (coordinate_profile_deriv_energy i hp (hx i) k)
      (div_nonneg (sq_nonneg (χ x)) (sq_nonneg t))
    have hn0 : 0 ≤ (χ x ^ 2 / t ^ 2) *
        (deriv Analysis.CutoffProfile.value (logLimit (coord n i) (fun _ => 0) x / t)^2 *
          weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x) := by
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (weightedPair_nonneg hp _))
    calc
      _ = (∏ j ∈ s.erase i, q j)^2 * ((χ x^2 / t^2) *
          (deriv Analysis.CutoffProfile.value (logLimit (coord n i) (fun _ => 0) x / t)^2 *
            weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x)) := by
        dsimp only [b]
        ring_nf
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hq2 hn0
      _ ≤ _ := by convert hderiv using 1 <;> dsimp [c, G, t] <;> ring
  have hsG : (∑ i ∈ s, c * G i) ≤ c * ∑ i, G i := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hG i)
  have hsum := weightedPair_add_finset_bound hp s (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x)
    (fun i => b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
  let xU : regularSet n ⊤ s := ⟨x, (mem_regularSet_iff ⊤ s x).mpr
    ⟨Set.mem_univ x, fun i _ => hx i⟩⟩
  have hde := fderiv_crossingCut_sub s χ.contDiff k xU
  change fderiv ℝ (crossingError n s r hr k) x = _ at hde
  change weightedPair (T x) _ _ ≤ _
  rw [hde]
  change weightedPair (T x) (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x +
    ∑ i ∈ s, b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x) _ ≤ _
  have h1 : weightedPair (T x) (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x)
      (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x) ≤
      (1 / t) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) * weightedEnergy T χ x) := by
    simp only [weightedPair_smul_left, weightedPair_smul_right]
    convert ha using 1 <;> dsimp [weightedEnergy] <;> ring
  have h2 : (∑ i ∈ s, weightedPair (T x)
      (b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)
      (b i • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x)) ≤ c * ∑ i, G i := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsG
    simp only [weightedPair_smul_left, weightedPair_smul_right]
    convert hb i using 1
    dsimp [weightedEnergy]
    ring
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))

private theorem crossing_energy_majorant {n : ℕ} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) (k : ℕ)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hp : PositiveWeight (T x)) (hx : ∀ i, coord n i x ≠ 0)
    (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hEb : weightedEnergy T (localCut n r hr) x ≤ D * ρ) :
    weightedEnergy T (crossingError n s r hr k) x ≤
      ((n : ℝ) + 3) *
        ((D / ((k : ℝ) + 1)) * ∑ i, logLimit (coord n i) (fun _ => 0) x * ρ +
          (4 * Analysis.CutoffProfile.derivBound ^ 2 / ((k : ℝ) + 1)^2) *
            ∑ i, localCut n r hr x ^ 2 * weightedEnergy T
              (logPotential (coord n i) (fun _ => 0) (epsilon k)) x) := by
  let t : ℝ := (k : ℝ) + 1
  let c : ℝ := 4 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2
  let H i := logLimit (coord n i) (fun _ => 0) x * ρ
  let G i := localCut n r hr x ^ 2 * weightedEnergy T
    (logPotential (coord n i) (fun _ => 0) (epsilon k)) x
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hsumraw : 0 ≤ ∑ i : Fin (n + 2), logLimit (coord n i) (fun _ => 0) x :=
    Finset.sum_nonneg (fun i _ => hn i)
  have hmul := mul_le_mul_of_nonneg_left hEb
    (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) ht.le) hsumraw)
  have hfirst : (1 / t) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) *
      weightedEnergy T (localCut n r hr) x) ≤ (D / t) * ∑ i, H i := by
    calc
      _ = ((1 / t) * ∑ i, logLimit (coord n i) (fun _ => 0) x) *
          weightedEnergy T (localCut n r hr) x := by ring
      _ ≤ ((1 / t) * ∑ i, logLimit (coord n i) (fun _ => 0) x) * (D * ρ) := hmul
      _ = _ := by simp only [H, ← Finset.sum_mul]; ring
  have hm0 : 0 ≤ (D / t) * ∑ i, H i + c * ∑ i, G i :=
    add_nonneg (mul_nonneg (div_nonneg hD ht.le)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) hρ)))
      (mul_nonneg hc (Finset.sum_nonneg (fun _ _ =>
        mul_nonneg (sq_nonneg _) (weightedPair_nonneg hp _))))
  have hcard : (s.card : ℝ) + 1 ≤ (n : ℝ) + 3 := by
    have hh : s.card ≤ n + 2 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
    have hh' : (s.card : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hh
    linarith
  exact (crossing_energy_pointwise s hr k hp hx hn).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcard hm0))

/-- A single geometry-only constant controls the whole finite product in every
native mixed weight, uniformly across the potential family. -/
theorem crossing_energy_bound (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Model (n + 2))), IsOpen Ω →
      Metric.closedBall 0 R ⊆ Ω → ∀ (s : Finset (Fin (n + 2)))
      (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily Ω R v A → ∀ k,
      Integrable (weightedEnergy (energyWeight v) (crossingError n s r hr k)) volume ∧
      0 ≤ (∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x) ∧
      (∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i := by
  let χ := localCut n r hr
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound
    (χ.contDiff : ContDiff ℝ ∞ (χ : Model (n + 2) → ℝ)) χ.hasCompactSupport
  obtain ⟨S, hS, hSb⟩ := coordinate_log_energy n r R hr hR hR1
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  have hB : 0 < B := MixedLogMass.bound_pos n (hr.trans hrq) hqR hR1
  let d : ℝ := n + 2
  let C := (d + 1) * d * (D * B + 4 * Analysis.CutoffProfile.derivBound ^ 2 * S)
  refine ⟨C, by dsimp [C, d]; positivity, ?_⟩
  intro Ω hΩ hb s v A hv k
  let T := energyWeight v
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons (fun x => ‖x‖ ^ 2) v
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  let t : ℝ := (k : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hv.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hv.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hv.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hv.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  let H := fun i x => logLimit (coord n i) (fun _ => 0) x * MixedLogMass.density w x
  have hm (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
      (∫ x in Metric.ball 0 q, H i x) ≤ B * ∏ j, A j := by
    simpa only [H, logLimit_coord, A', Fin.prod_cons, one_mul] using
      (coordinate_ball_mass (hr.trans hrq) hqR hR1 hΩ hb ⟨hws,hwp,hA',hwB⟩ i).1
  let G := fun i x => χ x ^ 2 * weightedEnergy T
    (logPotential (coord n i) (fun _ => 0) (epsilon k)) x
  have hg (i : Fin (n + 2)) : Integrable (G i) ∧ (∫ x, G i x) ≤ S * t * ∏ j, A j :=
    hSb Ω hΩ hb v A hv i k
  let F := weightedEnergy T (crossingError n s r hr k)
  have her := crossingError_smooth_compact n s r hr k
  have hi : Integrable F := compact_weighted_energy_integrable hΩ
    (energyWeight_contDiffOn hΩ hv.1) her.1 her.2
    ((crossingError_tsupport n s r hr k).trans (localCut_subset hr hR hb))
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (crossingError n s r hr k) := by
      intro h
      have hh := crossingError_tsupport n s r hr k h
      rw [(localCut n r hr).tsupport_eq] at hh
      exact hx (Metric.closedBall_subset_ball hrq hh)
    simp only [F, weightedEnergy, fderiv_of_notMem_tsupport ℝ hxe, weightedPair_zero_left]
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 q
    · exact weightedPair_nonneg (energyWeight_positive hΩ hv.1 hv.2.1
        (hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)))) _
    · rw [hz x hx]
  have hG0 (i : Fin (n + 2)) : ∀ x, 0 ≤ G i x := by
    intro x
    by_cases hx : x ∈ tsupport (χ : Model (n + 2) → ℝ)
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg
        (energyWeight_positive hΩ hv.1 hv.2.1 ((localCut_subset hr hR hb) hx)) _)
    · simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact le_rfl
  have hiH : IntegrableOn (fun x => ∑ i, H i x) (Metric.ball 0 q) volume :=
    integrable_finsetSum _ (fun i _ => (hm i).1)
  have hiG : Integrable (fun x => ∑ i, G i x) := integrable_finsetSum _ (fun i _ => (hg i).1)
  have hHB : (∫ x in Metric.ball 0 q, ∑ i, H i x) ≤ d * B * ∏ i, A i := by
    rw [integral_finsetSum _ (fun i _ => (hm i).1)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hm i).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] using hh
  have hGB : (∫ x in Metric.ball 0 q, ∑ i, G i x) ≤ d * S * t * ∏ i, A i := by
    apply le_trans (setIntegral_le_integral hiG (Eventually.of_forall
      (fun x => Finset.sum_nonneg (fun i _ => hG0 i x))))
    rw [integral_finsetSum _ (fun i _ => (hg i).1)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hg i).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] using hh
  let c : ℝ := 4 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 q)]
      (fun x => (d + 1) * ((D / t) * ∑ i, H i x + c * ∑ i, G i x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.mpr (ae_coord_ne_zero n))] with x hx hx0
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)
    have hp := energyWeight_positive hΩ hv.1 hv.2.1 (hb hxR)
    have hnorm : ‖x‖ ≤ 1 := by
      have hh : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
      linarith
    have hn i := coordinate_raw_nonneg i hnorm
    have htr : 0 ≤ weightedTrace (T x) (omega (n + 2)) :=
      hp.2 _ (omega_comp_complexJ _) (fun z => by rw [omega_diagonal]; positivity)
    have hd : MixedLogMass.density w x = 2 * weightedTrace (T x) (omega (n + 2)) := by
      rw [show w = Fin.cons (fun y => ‖y‖ ^ 2) v from rfl,
        density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
    have hEb : weightedEnergy T χ x ≤ D * MixedLogMass.density w x := by
      have hh := hDb (T x) hp x
      change weightedEnergy T χ x ≤ D * weightedTrace (T x) (omega (n + 2)) at hh
      rw [hd]
      nlinarith
    have hmaj := crossing_energy_majorant s hr k hp hx0 hn hD.le
      (density_nonneg hΩ hws hwp (hb hxR)) hEb
    convert hmaj using 1
    dsimp only [d, H, G, c]
    ring
  refine ⟨hi, integral_nonneg hF0, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 q, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 q, (d + 1) * ((D / t) * ∑ i, H i x + c * ∑ i, G i x) :=
      integral_mono_ae hi.integrableOn
        (((hiH.const_mul _).add (hiG.integrableOn.const_mul _)).const_mul _) hdom
    _ = (d + 1) * ((D / t) * (∫ x in Metric.ball 0 q, ∑ i, H i x) +
        c * (∫ x in Metric.ball 0 q, ∑ i, G i x)) := by
      rw [integral_const_mul, integral_add (hiH.const_mul _) (hiG.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (d + 1) * ((D / t) * (d * B * ∏ i, A i) + c * (d * S * t * ∏ i, A i)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hHB (by positivity))
          (mul_le_mul_of_nonneg_left hGB (by dsimp [c]; positivity))) (by dsimp [d]; positivity)
    _ = _ := by change _ = C / t * ∏ i, A i; dsimp only [C, c]; field_simp

/-- On each actual compact subset of the common regular domain, the whole product
is eventually exactly the original bump, uniformly on that subset. -/
theorem crossingCut_eventually_eq_on_compact {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    (χ : Model (n + 2) → ℝ) {K : Set (Model (n + 2))}
    (hK : IsCompact K) (hKU : K ⊆ (regularSet n Ω s : Set (Model (n + 2)))) :
    ∀ᶠ k in atTop, ∀ x ∈ K, crossingCut n s χ k x = χ x := by
  have hi (i : Fin (n + 2)) (hsi : i ∈ s) : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      divisorProfile (coord n i) (fun _ => 0) ((k : ℝ) + 1) x = 1 := by
    have hn : ∀ y ∈ (regularSet n Ω s : Set (Model (n + 2))), coord n i y ≠ 0 :=
      fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hsi
    have hc := ((contDiffOn_coordinate_log i hn).continuousOn).mono hKU
    obtain ⟨M, hM⟩ := hK.bddAbove_image hc
    obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hℓ : logLimit (coord n i) (fun _ => 0) x ≤ (k : ℝ) + 1 :=
      (hM (Set.mem_image_of_mem _ hx)).trans (by linarith)
    simp only [divisorProfile, ite_eq_right (hn x (hKU hx))]
    exact Analysis.CutoffProfile.one_of_le_one
      ((div_le_iff₀ (by positivity)).mpr (by simpa using hℓ))
  filter_upwards [(eventually_all_finset s).mpr hi] with k hk x hx
  simp only [crossingCut, Finset.prod_eq_one (fun i hi => hk i hi x hx), mul_one]

private theorem reciprocal_rate_tendsto {f : ℕ → ℝ} {C A : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hb : ∀ k, f k ≤ C / ((k : ℝ) + 1) * A) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) * A) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const A
    simpa only [mul_zero, zero_mul, mul_one_div] using h
  exact squeeze_zero h0 hb ht

/-- The complete coordinate-product mixed-capacity result, with one uniform geometric constant. -/
theorem mixed_crossing : MixedCrossingContract := by
  intro n r R hr hR hR1
  obtain ⟨E, hE, hEb⟩ := crossing_energy_bound n r R hr hR hR1
  let B := ((n + 2 : ℕ) : ℝ) * MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hB : 0 < B := mul_pos (by positivity)
    (MixedLogMass.bound_pos n (hr.trans (MixedLogMass.middle_between hR).1)
      (MixedLogMass.middle_between hR).2 hR1)
  let C := B + E
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s Ω hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hs := crossingCut_support s (localCut n r hr).hasCompactSupport
      (localCut_subset hr hR hb) k
    refine ⟨crossingCut_contDiff s (localCut n r hr).contDiff k, hs.1, ?_⟩
    have hsup : tsupport (localCut n r hr : Model (n + 2) → ℝ) = Metric.closedBall 0 r :=
      (localCut n r hr).tsupport_eq
    have hsub := hs.2
    rw [hsup] at hsub
    exact hsub
  · exact crossingCut_bounds s (fun _ => (localCut n r hr).nonneg)
  · exact fun _ hK hKU => crossingCut_eventually_eq_on_compact s (localCut n r hr) hK hKU
  · intro u A hu
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hu.2.2.1 i)
    have he (k : ℕ) := crossing_mass_bound hr hR hR1 Ω.isOpen hb s hu k
    have hb' (k : ℕ) : (∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hBC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩
  · intro v A hv
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hv.2.2.1 i)
    have he := hEb Ω Ω.isOpen hb s v A hv
    have hb' (k : ℕ) : (∫ x, weightedEnergy (energyWeight v) (crossingError n s r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hEC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩

private theorem mixedWedge_const {d : ℕ} (α : RealForm d 2) (k : ℕ) :
    mixedWedge k (fun _ => α) = Kahler.wedgePower α k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mixedWedge, Kahler.wedgePower, ih]

private theorem crossing_regular_integral_eq {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {F : Model (n + 2) → ℝ} (hF : ∀ x, x ∉ Ω → F x = 0) :
    (∫ x in (regularSet n Ω s : Set (Model (n + 2))), F x) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_all_iff.mpr (ae_coord_ne_zero n)] with x hx hxU
  exact hF x (fun hxΩ => hxU ((mem_regularSet_iff Ω s x).mpr ⟨hxΩ, fun i _ => hx i⟩))

private theorem physicalEnergy_eq_of_fderiv_eq {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1)))
    (hd : fderiv ℝ u x = fderiv ℝ v x) : physicalEnergy g u x = physicalEnergy g v x := by
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (n.factorial : ℝ) ≠ 0)
    (density_pos g x.property).ne')
  rw [← weightedEnergy_eq_physicalEnergy hg x hu, ← weightedEnergy_eq_physicalEnergy hg x hv]
  simp only [weightedEnergy, hd]

/-- On the actual inner region the product and its error have identical physical gradients. -/
theorem physicalEnergy_crossingCut_inner {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) {g : LocalMetric (n + 1) (regularSet n Ω s)}
    (hg : Hermitian g) (k : ℕ) (x : regularSet n Ω s) (hx : x ∈ innerRegion n Ω s r) :
    physicalEnergy g (crossingCut n s (localCut n r hr) k) x =
      physicalEnergy g (crossingError n s r hr k) x := by
  have hχ : ContDiff ℝ ∞ (localCut n r hr : Model (n + 2) → ℝ) := (localCut n r hr).contDiff
  have hc := crossingCut_contDiff s (localCut n r hr).contDiff k
  have he := (crossingError_smooth_compact n s r hr k).1
  apply physicalEnergy_eq_of_fderiv_eq hg x (hc.differentiable (by simp) x)
    (he.differentiable (by simp) x)
  have hxball : (x : Model (n + 2)) ∈ Metric.ball 0 (localCut n r hr).rIn := by
    simpa only [Metric.mem_ball, dist_zero_right, localCut, innerRegion, Set.mem_ofPred_eq] using hx
  have hdχ : fderiv ℝ (localCut n r hr : Model (n + 2) → ℝ) x = 0 := by
    rw [((localCut n r hr).eventuallyEq_one_of_mem_ball hxball).fderiv_eq]
    change fderiv ℝ (fun _ : Model (n + 2) => (1 : ℝ)) x = 0
    exact fderiv_const_apply 1
  change fderiv ℝ (crossingCut n s (localCut n r hr) k) x =
    fderiv ℝ (crossingCut n s (localCut n r hr) k -
      (localCut n r hr : Model (n + 2) → ℝ)) x
  rw [fderiv_sub (hc.differentiable (by simp) x)
    (hχ.differentiable (by simp) x), hdχ, sub_zero]

/-- All three physical rates are obtained from native mixed-form estimates and the
actual Riemannian volume, on the full common complement of the coordinate union. -/
theorem physical_recovery (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) (hR1 : R ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
      (Ω : TopologicalSpace.Opens (Model (n + 2))),
      Metric.closedBall 0 R ⊆ (Ω : Set (Model (n + 2))) →
      ∀ (v : Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A → ContDiffOn ℝ ∞ v Ω → IsPSHOn v Ω →
      (∀ x ∈ Metric.closedBall 0 R, |v x| ≤ A) →
      ∀ g : LocalMetric (n + 1) (regularSet n Ω s), Hermitian g →
      (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))), fundamentalForm g x = ddC v x) →
      ∀ k,
      Integrable (fun x : regularSet n Ω s => crossingError n s r hr k x ^ 2) (physicalMeasure g) ∧
      Integrable (fun x : regularSet n Ω s => physicalEnergy g (crossingError n s r hr k) x)
        (physicalMeasure g) ∧
      IntegrableOn (fun x : regularSet n Ω s =>
        physicalEnergy g (crossingCut n s (localCut n r hr) k) x)
        (innerRegion n Ω s r) (physicalMeasure g) ∧
      (∫ x : regularSet n Ω s, crossingError n s r hr k x ^ 2 ∂physicalMeasure g) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s, physicalEnergy g (crossingError n s r hr k) x
        ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s in innerRegion n Ω s r,
        physicalEnergy g (crossingCut n s (localCut n r hr) k) x ∂physicalMeasure g) ≤
        C * A ^ (n + 1) / ((k : ℝ) + 1) := by
  obtain ⟨C, hC, hCb⟩ := mixed_crossing n r R hr hR hR1
  refine ⟨C, hC, ?_⟩
  intro s Ω hb v A hA hv hp hbA g hg hw
  let U := regularSet n Ω s
  let u : Fin (n + 2) → Model (n + 2) → ℝ := fun _ => v
  let w : Fin (n + 1) → Model (n + 2) → ℝ := fun _ => v
  have hfamily (m : ℕ) : PshFamily (Ω : Set (Model (n + 2))) R
      (fun _ : Fin m => v) (fun _ => A) :=
    ⟨fun _ => hv, fun _ => hp, fun _ => hA, fun _ => hbA⟩
  have hm := ((hCb s Ω hb).2.2.2.1 u (fun _ => A) (hfamily (n + 2))).1
  have he := ((hCb s Ω hb).2.2.2.2 w (fun _ => A) (hfamily (n + 1))).1
  have hfM : (1 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
  have hfE : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hfM0 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hfE0 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hwM (x : U) : MixedLogMass.density u x =
      ((n + 2).factorial : ℝ) * Kahler.density g x := by
    change topCoeff (n := n + 1) rfl (mixedWedge (n + 2) (fun _ => ddC v x)) = _
    rw [mixedWedge_const, ← hw x x.property]
    exact topCoeff_wedgePower hg x.property
  have hwE (x : U) : energyWeight w x = Kahler.weight g x := by
    change mixedWedge (n + 1) (fun _ => ddC v x) = _
    rw [mixedWedge_const, ← hw x x.property]
    rfl
  have hmass (k : ℕ) :
      Integrable (fun x : U => crossingError n s r hr k x ^ 2) (physicalMeasure g) ∧
      (∫ x : U, crossingError n s r hr k x ^ 2 ∂physicalMeasure g) =
        (1 / ((n + 2).factorial : ℝ)) *
          ∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x := by
    have ht := Semipositive.physical_integral_of_weighted hg
      (fun x => crossingError n s r hr k x ^ 2 * MixedLogMass.density u x)
      (fun x : U => crossingError n s r hr k x ^ 2) ((n + 2).factorial : ℝ) hfM0
      (fun x => by rw [hwM x]; ring) (hm k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply crossing_regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (crossingError n s r hr k) :=
      fun h => hx ((crossingError_tsupport n s r hr k).trans (localCut_subset hr hR hb) h)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have henergy (k : ℕ) :
      Integrable (fun x : U => physicalEnergy g (crossingError n s r hr k) x) (physicalMeasure g) ∧
      (∫ x : U, physicalEnergy g (crossingError n s r hr k) x ∂physicalMeasure g) =
        (1 / ((n + 1).factorial : ℝ)) *
          ∫ x, weightedEnergy (energyWeight w) (crossingError n s r hr k) x := by
    have heq (x : U) : weightedEnergy (energyWeight w) (crossingError n s r hr k) x =
        ((n + 1).factorial : ℝ) * Kahler.density g x *
          physicalEnergy g (crossingError n s r hr k) x := by
      change weightedPair (energyWeight w x) _ _ = _
      rw [hwE x]
      exact weightedEnergy_eq_physicalEnergy hg x
        ((crossingError_smooth_compact n s r hr k).1.differentiable (by simp) x)
    have ht := Semipositive.physical_integral_of_weighted hg
      (weightedEnergy (energyWeight w) (crossingError n s r hr k))
      (fun x : U => physicalEnergy g (crossingError n s r hr k) x) ((n + 1).factorial : ℝ) hfE0
      heq (he k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply crossing_regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (crossingError n s r hr k) :=
      fun h => hx ((crossingError_tsupport n s r hr k).trans (localCut_subset hr hR hb) h)
    simp only [weightedEnergy, fderiv_of_notMem_tsupport ℝ hn, weightedPair_zero_left]
  have hbm (k : ℕ) : (∫ x : U, crossingError n s r hr k x ^ 2 ∂physicalMeasure g) ≤
      C * A ^ (n + 2) / ((k : ℝ) + 1) := by
    rw [(hmass k).2]
    calc
      _ ≤ ∫ x, crossingError n s r hr k x ^ 2 * MixedLogMass.density u x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (hm k).2.1 hfM
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 2) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (hm k).2.2
      _ = _ := by ring
  have hbe (k : ℕ) : (∫ x : U, physicalEnergy g (crossingError n s r hr k) x
      ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) := by
    rw [(henergy k).2]
    calc
      _ ≤ ∫ x, weightedEnergy (energyWeight w) (crossingError n s r hr k) x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (he k).2.1 hfE
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 1) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (he k).2.2
      _ = _ := by ring
  intro k
  have hinner : MeasurableSet (innerRegion n Ω s r) :=
    (isOpen_lt continuous_subtype_val.norm continuous_const).measurableSet
  have hiEq : (fun x : U => physicalEnergy g (crossingError n s r hr k) x) =ᵐ[
      (physicalMeasure g).restrict (innerRegion n Ω s r)]
      (fun x : U => physicalEnergy g (crossingCut n s (localCut n r hr) k) x) := by
    filter_upwards [ae_restrict_mem hinner] with x hx
    exact (physicalEnergy_crossingCut_inner s hr hg k x hx).symm
  refine ⟨(hmass k).1, (henergy k).1, ((henergy k).1.integrableOn).congr hiEq, hbm k, hbe k, ?_⟩
  calc
    _ = ∫ x : U in innerRegion n Ω s r,
        physicalEnergy g (crossingError n s r hr k) x ∂physicalMeasure g :=
      integral_congr_ae hiEq.symm
    _ ≤ ∫ x : U, physicalEnergy g (crossingError n s r hr k) x ∂physicalMeasure g :=
      setIntegral_le_integral (henergy k).1 (Eventually.of_forall
        (fun x => physicalEnergy_nonneg g _ x))
    _ ≤ _ := hbe k

/-- Uniform physical capacity for every member of the original common C0 family. -/
theorem physical_family : PhysicalFamilyContract := by
  intro n r R hr hR hR1
  obtain ⟨C, hC, hCb⟩ := physical_recovery n r R hr hR hR1
  refine ⟨C, hC, ?_⟩
  intro s Ω hb ι v A hA hv hp hbA g hg hw
  have hrate (a : ι) := hCb s Ω hb (v a) A hA (hv a) (hp a) (hbA a) (g a) (hg a) (hw a)
  refine ⟨hrate, ?_⟩
  intro ε hε
  have ht (m : ℕ) : Tendsto (fun k : ℕ => C * A ^ m / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * A ^ m)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((ht (n + 2)).eventually (gt_mem_nhds hε)).and ((ht (n + 1)).eventually (gt_mem_nhds hε)))
  refine ⟨K, ?_⟩
  intro k hk a
  exact ⟨((hrate a k).2.2.2.1).trans_lt (hK k hk).1,
    ((hrate a k).2.2.2.2.1).trans_lt (hK k hk).2,
    ((hrate a k).2.2.2.2.2).trans_lt (hK k hk).2⟩

/-- The entire original coordinate-union capacity family. -/
theorem full_contract : FullContract := ⟨permutation, mixed_crossing, physical_family⟩

end DifferentialGeometry.ComplexDifferential.UniformCrossingCapacity
