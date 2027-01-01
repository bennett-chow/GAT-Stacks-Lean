import IndexTheory.SpinCIndex.ConnectionColumnFrame
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace
import IndexTheory.SpinCIndex.DirectionalPullback

/-!
# The original connection Laplacian in an output-column frame

Contract the SAME geometric bundle Hessian and retain its Levi-Civita
correction. The actual column form is minus the pinned coframe form. At a
normal centre its zero value and contracted first derivative give the ordinary
second derivatives, including under an actual parameter-map pullback.

The local regularity, radial-frame and normal-jet hypotheses still require
geometric producers. No full coordinate operator, curvature formula or second
heat coefficient is assumed as an input to these comparisons.
-/

noncomputable section
open Bundle DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Contract the actual bundle Hessian in a tangent frame orthonormal at the
point, retaining the original Levi-Civita correction and column sign. -/
private theorem column_rawBundleConnLap_first
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x) :
    q x (rawBundleConnLap g cov σ x) = ∑ i,
      (mvfderiv I (fun y => q y (cov σ y (e i y))) x (e i x) +
        columnConnectionForm cov q x (e i x) (q x (cov σ x (e i x))) -
        (mvfderiv I (fun y => q y (σ y)) x (LeviCivita g (e i) x (e i x)) +
          columnConnectionForm cov q x (LeviCivita g (e i) x (e i x)) (q x (σ x)))) := by
  have hDσ := (hc.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)
  rw [rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal g cov hDσ e he heDiff,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub, column_covariantDerivative cov q hq (hDσ.clm_bundle_apply (heDiff i)),
    column_covariantDerivative cov q hq (hσ.mdifferentiableAt (by norm_num))
      (LeviCivita g (e i) x (e i x))]


/-- The actual connection Laplacian in output-column coefficients, contracted
in a tangent frame orthonormal at the point. All derivative hypotheses are
local regularity; the original operator is not replaced by a coordinate one. -/
theorem column_rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (σ y)) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov q y (e i y)) x)
    (hDW : ∀ i, MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I (fun z => q z (σ z)) y (e i y)) x) :
    let W := fun y => q y (σ y)
    let a := fun i y => columnConnectionForm cov q y (e i y)
    q x (rawBundleConnLap g cov σ x) = ∑ i,
      (mvfderiv I (fun y => mvfderiv I W y (e i y)) x (e i x) +
        (mvfderiv I (a i) x (e i x)) (W x) +
        a i x (mvfderiv I W x (e i x)) + a i x (mvfderiv I W x (e i x)) +
        a i x (a i x (W x)) -
        (mvfderiv I W x (LeviCivita g (e i) x (e i x)) +
          columnConnectionForm cov q x (LeviCivita g (e i) x (e i x)) (W x))) := by
  let W := fun y => q y (σ y)
  let a := fun i y => columnConnectionForm cov q y (e i y)
  have hσnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have hf (i : Fin (Module.finrank ℝ E)) :
      (fun y => q y (cov σ y (e i y))) =ᶠ[𝓝 x]
      (fun y => mvfderiv I W y (e i y) + a i y (W y)) := by
    filter_upwards [hq, hσnear] with y hqy hσy
    exact column_covariantDerivative cov q hqy hσy (e i y)
  rw [column_rawBundleConnLap_first g cov q hq.self_of_nhds hσ e he heDiff]
  apply Finset.sum_congr rfl
  intro i _
  have hd : mvfderiv I (fun y => q y (cov σ y (e i y))) x =
      mvfderiv I (fun y => mvfderiv I W y (e i y) + a i y (W y)) x :=
    (hf i).mfderiv_eq
  have hadd : mvfderiv I (fun y => mvfderiv I W y (e i y) + a i y (W y)) x =
      mvfderiv I (fun y => mvfderiv I W y (e i y)) x +
        mvfderiv I (fun y => a i y (W y)) x :=
    mvfderiv_add (hDW i) ((ha i).clm_apply hW)
  have happ : mvfderiv I (fun y => a i y (W y)) x =
      (a i x).comp (mvfderiv I W x) +
        (ContinuousLinearMap.apply ℝ F (W x)).comp (mvfderiv I (a i) x) :=
    (ha i).mvfderiv_clm_apply hW
  have hp : q x (cov σ x (e i x)) = mvfderiv I W x (e i x) + a i x (W x) :=
    (hf i).self_of_nhds
  rw [hd, hadd, happ, hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, map_add]
  abel


/-- At a normal centre, vanishing of the actual column coefficients and their
contracted first derivative leaves the ordinary second directional derivatives.
The hypotheses do not assume any formula for the connection Laplacian. -/
theorem column_rawBundleConnLap_of_normalFrame
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (σ y)) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov q y (e i y)) x)
    (hDW : ∀ i, MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I (fun z => q z (σ z)) y (e i y)) x)
    (ha0 : ∀ i, columnConnectionForm cov q x (e i x) = 0)
    (hda0 : (∑ i, mvfderiv I (fun y => columnConnectionForm cov q y (e i y))
      x (e i x)) = 0)
    (hLC : ∀ i, LeviCivita g (e i) x (e i x) = 0) :
    q x (rawBundleConnLap g cov σ x) =
      ∑ i, mvfderiv I (fun y => mvfderiv I (fun z => q z (σ z)) y (e i y))
        x (e i x) := by
  have h := column_rawBundleConnLap g cov q hq hσ e he heDiff hW ha hDW
  dsimp only at h
  simp only [ha0, hLC, zero_apply, map_zero, add_zero, sub_zero] at h
  rw [Finset.sum_add_distrib] at h
  have hz : (∑ i, (mvfderiv I (fun y => columnConnectionForm cov q y (e i y))
      x (e i x)) (q x (σ x))) = 0 := by
    simpa using congrArg (fun A : F →L[ℝ] F => A (q x (σ x))) hda0
  simpa only [hz, add_zero] using h

/-- The original bundle Laplacian equals the second derivatives of the actual
pulled-back column when the supplied frame has the normal-centre first jets.
The parameter map and tangent fields are tied by their actual differential. -/
theorem column_rawBundleConnLap_pullback
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {Φ : E → M} {u : E}
    (hq : ∀ᶠ y in 𝓝 (Φ u), ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ u))
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner (Φ u) (e i (Φ u)) (e j (Φ u)) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) (Φ u))
    (hW : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y => q y (σ y)) (Φ u))
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov q y (e i y)) (Φ u))
    (hDW : ∀ i, MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I (fun z => q z (σ z)) y (e i y)) (Φ u))
    (ha0 : ∀ i, columnConnectionForm cov q (Φ u) (e i (Φ u)) = 0)
    (hda0 : (∑ i, mvfderiv I (fun y => columnConnectionForm cov q y (e i y))
      (Φ u) (e i (Φ u))) = 0)
    (hLC : ∀ i, LeviCivita g (e i) (Φ u) (e i (Φ u)) = 0)
    (v : Fin (Module.finrank ℝ E) → E) (hΦ : ContMDiffAt 𝓘(ℝ, E) I 2 Φ u)
    (heΦ : ∀ i, ∀ᶠ z in 𝓝 u, mfderiv 𝓘(ℝ, E) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm (v i)) = e i (Φ z)) :
    q (Φ u) (rawBundleConnLap g cov σ (Φ u)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) u (v i) (v i) := by
  rw [column_rawBundleConnLap_of_normalFrame g cov q hq hσ e he heDiff
    (hW.mdifferentiableAt (by norm_num)) ha hDW ha0 hda0 hLC]
  apply Finset.sum_congr rfl
  intro i _
  exact secondDirectionalDerivative_pullback (v i) (e i) hΦ hW (hDW i) (heΦ i)

end IndexTheory.SpinCIndex
