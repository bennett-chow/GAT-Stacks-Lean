/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.RadialFlat
import RicciFlow.Geometry.LieGroup.LocalParameterizedODE

/-! # Smooth local Maurer–Cartan development in the actual group

A smooth vector-valued one-form, flat near the origin, is locally the pullback
of the actual left Maurer–Cartan form. The developing map is produced by the
actual radial group ODE, and its entire differential is proved using the
vanishing residual. A fixed positive short time is absorbed by domain dilation.
The map is normalized at the origin by actual left translation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A smooth one-form flat near zero has an actual normalized smooth local
Maurer–Cartan development. No coframe, nilpotence, or simple connectivity is
needed for this local existence theorem. The coefficients are globally smooth;
flatness is required only on the specified open neighborhood. -/
theorem exists_smooth_local_development (omega : P → P →L[ℝ] E)
    (homega : ContDiff ℝ ∞ omega) {V : Set P} (hV : IsOpen V) (h₀V : (0 : P) ∈ V)
    (hflat : ∀ x ∈ V, ∀ u v, maurerCartanDefect (I := I) (G := G) omega x u v = 0) :
    ∃ (f : P → G) (U : Set P), IsOpen U ∧ (0 : P) ∈ U ∧ U ⊆ V ∧
      ContMDiff 𝓘(ℝ, P) I ∞ f ∧ f 0 = 1 ∧
      ∀ x ∈ U, ∀ v : P, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v =
        omega x v := by
  obtain ⟨γ, W, T, hγ, hzero, hW, h₀W, hT, hode⟩ :=
    exists_smooth_local_group_ode (I := I) (G := G)
      (radialVelocity omega) (contDiff_radialVelocity omega homega) (0 : P)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.inter hV).mem_nhds ⟨h₀W, h₀V⟩)
  let d : ℝ := min T 1
  have hd : 0 < d := lt_min hT zero_lt_one
  let τ : ℝ := d / 2
  have hτ : 0 < τ := half_pos hd
  have hτJ : τ ∈ Set.Ioo (-d) d := ⟨by dsimp [τ]; linarith, half_lt_self hd⟩
  let S : Set (ℝ × P) := Set.Ioo (-T) T ×ˢ W
  have hS : IsOpen S := isOpen_Ioo.prod hW
  have hodeS : ∀ q ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (radialVelocity omega q) (γ q))) :=
    fun q hq => hode q.2 hq.2 q.1 hq.1
  have hradial (x : P) (hx : x ∈ Metric.ball (0 : P) r) (t : ℝ)
      (ht : t ∈ Set.Ioo (-d) d) (v : P) :
      (show E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ × P))
        γ (t, x) (0, v)) = t • omega (t • x) v := by
    apply sub_eq_zero.mp
    exact radialResidual_eq_zero_of_flat γ hγ 1 hzero omega homega hS hodeS
      Set.ordConnected_Ioo ⟨neg_neg_of_pos hd, hd⟩ x v
      (fun s hs => ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left T 1)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_left T 1)⟩, (hball hx).1⟩)
      (fun s hs => hflat (s • x) (hball (by
        rw [Metric.mem_ball, dist_zero_right]
        have hs₁ : |s| ≤ 1 := (abs_lt.mpr hs).le.trans (min_le_right T 1)
        calc ‖s • x‖ = |s| * ‖x‖ := norm_smul s x
          _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hs₁
          _ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx)).2 v x) t ht
  let φ : P → ℝ × P := fun x => (τ, τ⁻¹ • x)
  have hφ : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℝ × P) ∞ φ :=
    (contDiff_const.prodMk (contDiff_id.const_smul τ⁻¹)).contMDiff
  let raw : P → G := γ ∘ φ
  have hraw : ContMDiff 𝓘(ℝ, P) I ∞ raw := hγ.comp hφ
  let f : P → G := fun x => (raw 0)⁻¹ * raw x
  let U : Set P := V ∩ (fun x : P => τ⁻¹ • x) ⁻¹' Metric.ball 0 r
  have hU : IsOpen U := hV.inter
    (Metric.isOpen_ball.preimage (continuous_const.smul continuous_id))
  have h₀U : (0 : P) ∈ U :=
    ⟨h₀V, by simpa using (Metric.mem_ball_self (x := (0 : P)) hr)⟩
  have hf : ContMDiff 𝓘(ℝ, P) I ∞ f := contMDiff_const.mul hraw
  refine ⟨f, U, hU, h₀U, fun _ hx => hx.1, hf, by simp [f], ?_⟩
  intro x hx v
  have hφd : HasFDerivAt φ
      ((0 : P →L[ℝ] ℝ).prod (τ⁻¹ • ContinuousLinearMap.id ℝ P)) x :=
    (hasFDerivAt_const τ x).prodMk ((hasFDerivAt_id x).const_smul τ⁻¹)
  have hdr := (hγ.mdifferentiableAt (by simp) (x := φ x)).hasMFDerivAt.comp x
    hφd.hasMFDerivAt
  have hdl := ((contMDiff_mul_left (I := I) (n := ∞) (a := (raw 0)⁻¹)).mdifferentiableAt
    (by simp) (x := raw x)).hasMFDerivAt.comp x hdr
  change maurerCartan (I := I) (f x) (mfderiv 𝓘(ℝ, P) I f x v) = _
  erw [hdl.mfderiv]
  change maurerCartan (I := I) ((raw 0)⁻¹ * raw x)
    (mfderiv I I (fun g : G => (raw 0)⁻¹ * g) (raw x)
      (mfderiv 𝓘(ℝ, ℝ × P) I γ (τ, τ⁻¹ • x) (0, τ⁻¹ • v))) = _
  rw [maurerCartan_mfderiv_mul_left]
  have he := hradial (τ⁻¹ • x) hx.2 τ hτJ (τ⁻¹ • v)
  simpa only [map_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] using! he

end LieGroup
