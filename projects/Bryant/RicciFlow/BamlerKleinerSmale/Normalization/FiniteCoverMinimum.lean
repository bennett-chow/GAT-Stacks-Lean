/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Descent
import RicciFlow.Geometry.Integration.RiemannianFiniteCover

/-!
# The intrinsic normalization minimum on a finite quotient

Only actual downstairs admissible exponents are pulled upstairs. Uniqueness
uses the known global upstairs minimum, without asserting that arbitrary
upstairs competitors descend. The intrinsic headline retains membership.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open RoundThreeSphere

namespace SphericalNormalization

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The existing objective is multiplied by the genuine sheet number. -/
theorem intrinsicObjective_localPullMetric [CompactSpace M] [CompactSpace N]
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (k : ℕ)
    (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) :
    intrinsicObjective (localPullMetric g π hπ) (u.comp π) =
      (k : ℝ) * intrinsicObjective g u :=
  integral_comp_localPullMetric_of_encard π hπ g k hk
    ⟨fun x => Real.exp (-(u x)), Real.continuous_exp.comp u.contMDiff.continuous.neg⟩

/-- Downstairs admissibility is exactly the actual upstairs admissibility of its pullback. -/
theorem mem_roundExponents_localPullMetric_iff
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) :
    u.comp π ∈ roundExponents (localPullMetric g π hπ) ↔ u ∈ roundExponents g := by
  change (∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
    Riemannian.sectionalCurvature (conformalMetric (localPullMetric g π hπ) (u.comp π))
      x v w = 1) ↔ _
  rw [← SmoothRiemannianMetric.localPullMetric_conformalMetric]
  exact Curvature.sectionalCurvature_localPullMetric_iff π hπ hsurj _ 1

/-- A genuine positive sheet count and the actual upstairs global minimum prove
unique downstairs minimality without asserting all upstairs competitors descend. -/
theorem isMinOn_intrinsicObjective_descended_iff [CompactSpace M] [CompactSpace N]
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) :
    (u ∈ roundExponents g ∧ IsMinOn (intrinsicObjective g) (roundExponents g) u) ↔
      u = descendedSelectedExponent π hπ hsurj hreg g η ψ hψ := by
  let d := descendedSelectedExponent π hπ hsurj hreg g η ψ hψ
  have hd : d.comp π = selectedExponent (localPullMetric g π hπ) η
      (coordinatesOfDiffeomorph ψ) := by
    ext x
    exact descendedSelectedExponent_apply π hπ hsurj hreg g η ψ hψ x
  have had : d ∈ roundExponents g := by
    apply (mem_roundExponents_localPullMetric_iff π hπ hsurj g d).mp
    rw [hd]
    exact selectedExponent_mem_roundExponents _ η ψ hψ
  have hmin := isMinOn_intrinsicObjective_selectedExponent (localPullMetric g π hπ) η ψ hψ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  constructor
  · rintro ⟨hu, hmu⟩
    have hup : IsMinOn (intrinsicObjective (localPullMetric g π hπ))
        (roundExponents (localPullMetric g π hπ)) (u.comp π) := by
      intro v hv
      calc
        intrinsicObjective (localPullMetric g π hπ) (u.comp π) =
            (k : ℝ) * intrinsicObjective g u := intrinsicObjective_localPullMetric π hπ g k hk u
        _ ≤ (k : ℝ) * intrinsicObjective g d := mul_le_mul_of_nonneg_left (hmu had) hkR.le
        _ = intrinsicObjective (localPullMetric g π hπ)
            (selectedExponent (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ)) := by
          rw [← hd, intrinsicObjective_localPullMetric π hπ g k hk d]
        _ ≤ intrinsicObjective (localPullMetric g π hπ) v := hmin hv
    have he := (isMinOn_intrinsicObjective_iff _ η ψ hψ (u.comp π)).mp
      ⟨(mem_roundExponents_localPullMetric_iff π hπ hsurj g u).mpr hu, hup⟩
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (DFunLike.congr_fun he x).trans
      (descendedSelectedExponent_apply π hπ hsurj hreg g η ψ hψ x).symm
  · rintro rfl
    refine ⟨had, ?_⟩
    intro v hv
    apply (mul_le_mul_iff_right₀ hkR).mp
    rw [← intrinsicObjective_localPullMetric π hπ g k hk d,
      ← intrinsicObjective_localPullMetric π hπ g k hk v, hd]
    exact hmin ((mem_roundExponents_localPullMetric_iff π hπ hsurj g v).mpr hv)

variable [CompactSpace M] [CompactSpace N]

omit [T2Space N] [CompactSpace N] in
/-- The actual descended smooth exponent has precisely the selected upstairs pullback. -/
theorem descendedSelectedExponent_comp
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ).comp π =
      selectedExponent (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) := by
  ext x
  exact descendedSelectedExponent_apply π hπ hsurj hreg g η ψ hψ x

omit [CompactSpace N] in
/-- The actual descended exponent is intrinsically admissible. -/
theorem descendedSelectedExponent_mem_roundExponents
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    descendedSelectedExponent π hπ hsurj hreg g η ψ hψ ∈ roundExponents g := by
  apply (mem_roundExponents_localPullMetric_iff π hπ hsurj g _).mp
  rw [descendedSelectedExponent_comp]
  exact selectedExponent_mem_roundExponents _ η ψ hψ

/-- The actual descended exponent minimizes the entire downstairs admissible set. -/
theorem isMinOn_intrinsicObjective_descended
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    IsMinOn (intrinsicObjective g) (roundExponents g)
      (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ) :=
  ((isMinOn_intrinsicObjective_descended_iff π hπ hsurj hreg k hkpos hk g η ψ hψ _).mpr rfl).2

/-- Exactly one admissible exponent minimizes the genuine quotient integral. -/
theorem existsUnique_descended_intrinsic_minimizer
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    ∃! u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯,
      u ∈ roundExponents g ∧ IsMinOn (intrinsicObjective g) (roundExponents g) u := by
  refine ⟨descendedSelectedExponent π hπ hsurj hreg g η ψ hψ,
    (isMinOn_intrinsicObjective_descended_iff
      π hπ hsurj hreg k hkpos hk g η ψ hψ _).mpr rfl, ?_⟩
  intro u hu
  exact (isMinOn_intrinsicObjective_descended_iff π hπ hsurj hreg k hkpos hk g η ψ hψ u).mp hu

/-- Every actual admissible quotient exponent obeys the attained sharp lower bound. -/
theorem intrinsicObjective_descended_le
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    {u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯} (hu : u ∈ roundExponents g) :
    intrinsicObjective g (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ) ≤
      intrinsicObjective g u :=
  isMinOn_intrinsicObjective_descended π hπ hsurj hreg k hkpos hk g η ψ hψ hu

/-- Equality in the intrinsic quotient bound characterizes the actual descended exponent. -/
theorem intrinsicObjective_eq_descended_iff
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    {u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯} (hu : u ∈ roundExponents g) :
    intrinsicObjective g u =
      intrinsicObjective g (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ) ↔
      u = descendedSelectedExponent π hπ hsurj hreg g η ψ hψ := by
  constructor
  · intro he
    apply (isMinOn_intrinsicObjective_descended_iff π hπ hsurj hreg k hkpos hk g η ψ hψ u).mp
    refine ⟨hu, ?_⟩
    intro v hv
    rw [he]
    exact intrinsicObjective_descended_le π hπ hsurj hreg k hkpos hk g η ψ hψ hv
  · rintro rfl
    rfl

/-- The attained quotient value is the literal upstairs mass/moment value divided by degree. -/
theorem intrinsicObjective_descendedSelectedExponent
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    intrinsicObjective g (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ) =
      (k : ℝ)⁻¹ * Real.sqrt
        ((WeightedSphereMoments.mass
          (riemannianVolumeMeasure 𝓘(ℝ, E) M (localPullMetric g π hπ)) (weight η)) ^ 2 -
        ‖WeightedSphereMoments.moment
          (riemannianVolumeMeasure 𝓘(ℝ, E) M (localPullMetric g π hπ)) (weight η)
          (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val)‖ ^ 2) := by
  have he := intrinsicObjective_localPullMetric π hπ g k hk
    (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ)
  rw [descendedSelectedExponent_comp, intrinsicObjective_selectedExponent] at he
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  rw [he]
  simp [hkR]

end SphericalNormalization
