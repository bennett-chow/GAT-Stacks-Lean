/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.CutoffMaximum
import Mathlib.Topology.Order.Compact

/-! # The local Li--Yau estimate from compact cutoff lower supports -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A continuous compact cutoff with actual smooth lower supports gives the
local Li--Yau estimate. The time slab lies in the regular interval so that
initially shifted heat kernels can be used without an initial singularity.
The space-time maximum is obtained internally. -/
theorem liYau_bound_of_lower_supports
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.regular)
    {η : M → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ x ∈ tsupport η, ∀ v : TangentSpace I x,
      -κ * g.inner x v v ≤ ricciTensor g x v v)
    (hsupport : ∀ x, 0 < η x → ∃ ζ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ζ x ∧ ζ x = η x ∧
      (∀ᶠ y in 𝓝 x, ζ y ≤ η y) ∧
      g.inner x (gradientFun g ζ x) (gradientFun g ζ x) ≤ A * ζ x ∧
      -B ≤ laplacian (LeviCivita g) g ζ x)
    (o : M) (hηo : η o = 1) :
    liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) T o ≤
      2 * (Module.finrank ℝ E : ℝ) *
        (1 / T + B + (2 + 2 * (Module.finrank ℝ E : ℝ)) * A + 2 * κ) := by
  let Q := liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z))
  let F : ℝ → M → ℝ := fun t y => t * η y * Q t y
  let n : ℝ := Module.finrank ℝ E
  let S := B + (2 + 2 * n) * A + 2 * κ
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  change Q T o ≤ 2 * n * (1 / T + B + (2 + 2 * n) * A + 2 * κ)
  by_cases hQo : Q T o ≤ 0
  · exact hQo.trans (by positivity)
  have hQop : 0 < Q T o := lt_of_not_ge hQo
  have ho : o ∈ tsupport η := subset_tsupport η (by
    change η o ≠ 0
    rw [hηo]
    exact one_ne_zero)
  have hQOn := liYauQuantityWithParameter_contMDiffOn g 2 u hu hslice hpos
  have hcont : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc 0 T ×ˢ tsupport η) :=
    (continuous_fst.mul (hη.comp continuous_snd)).continuousOn.mul
      (hQOn.continuousOn.mono (fun p hp => ⟨hslab hp.1, mem_univ p.2⟩))
  obtain ⟨⟨s, x⟩, hsx, hmax⟩ := (isCompact_Icc.prod hηc).exists_isMaxOn
    ⟨(T, o), ⟨⟨hT.le, le_rfl⟩, ho⟩⟩ hcont
  have hFo : F T o = T * Q T o := by simp only [F, hηo, mul_one]
  have hFx : 0 < F s x := (hFo.symm ▸ mul_pos hT hQop).trans_le
    (hmax ⟨⟨hT.le, le_rfl⟩, ho⟩)
  have hs : 0 < s := by
    refine lt_of_le_of_ne hsx.1.1 ?_
    intro hz
    have hz' : s = 0 := hz.symm
    simp only [F, hz', zero_mul] at hFx
    exact lt_irrefl _ hFx
  have hηx : 0 < η x := by
    by_contra hnot
    have hz : η x = 0 := le_antisymm (le_of_not_gt hnot) (hηrange x).1
    simp only [F, hz, mul_zero, zero_mul] at hFx
    exact lt_irrefl _ hFx
  have hQx : 0 < Q s x := by
    change 0 < s * η x * Q s x at hFx
    exact pos_of_mul_pos_right hFx (mul_nonneg hs.le hηx.le)
  have hmaxall (τ : ℝ) (hτ : τ ∈ Icc 0 T) (y : M) : F τ y ≤ F s x := by
    by_cases hy : y ∈ tsupport η
    · exact @hmax (τ, y) ⟨hτ, hy⟩
    · simp only [F, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]
      exact hFx.le
  have hspatial (y : M) : η y * Q s y ≤ η x * Q s x := by
    have hh := hmaxall s hsx.1 y
    change s * η y * Q s y ≤ s * η x * Q s x at hh
    exact (mul_le_mul_iff_right₀ hs).mp (by simpa only [mul_assoc] using hh)
  have hsreg := hslab hsx.1
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q s) := by
    intro y
    exact (hQOn.contMDiffAt (x := (s, y)) ((D.regular_isOpen.prod isOpen_univ).mem_nhds
      ⟨hsreg, mem_univ y⟩)).comp (x := y) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hQt : DifferentiableAt ℝ (fun τ => Q τ x) s := by
    have hat : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun τ => Q τ x) s :=
      (hQOn.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds
        ⟨hsreg, mem_univ x⟩)).comp (x := s) (contMDiffAt_id.prodMk contMDiffAt_const)
    exact hat.mdifferentiableAt (by simp) |>.differentiableAt
  have htmax : IsMaxOn (fun τ => F τ x) (Icc 0 s) s := by
    intro τ hτ
    exact hmaxall τ ⟨hτ.1, hτ.2.trans hsx.1.2⟩ x
  have htime : 0 ≤ deriv (fun τ => F τ x) s :=
    DifferentialGeometry.Analysis.Calculus.deriv_nonneg_at_right_endpoint_of_isMaxOn_Icc
      hs htmax (((differentiableAt_id.mul_const (η x)).mul hQt).hasDerivAt)
  obtain ⟨ζ, hζ, hζx, hζlower, hζgrad, hζlap⟩ := hsupport x hηx
  have hnear : ∀ᶠ y in 𝓝 x, 0 < Q s y :=
    hQs.continuous.continuousAt.eventually (Ioi_mem_nhds hQx)
  have hmaxζ : IsLocalMax (fun y => ζ y * Q s y) x := by
    filter_upwards [hζlower, hnear] with y hy hqy
    rw [hζx]
    exact (mul_le_mul_of_nonneg_right hy hqy.le).trans (hspatial y)
  have hb := liYau_cutoff_max_bound g u hu hslice hpos hpde hsreg hs x hζ hκ hA hB
    (hRic x hsx.2) (hζx.symm ▸ hηx) (hζx.symm ▸ (hηrange x).2) hQx.le
    hζgrad hζlap hmaxζ (by simpa only [hζx] using htime)
  rw [hζx] at hb
  have hbtime := mul_le_mul_of_nonneg_left hb hs.le
  have heq : s * (2 * n * (1 / s + B + (2 + 2 * n) * A + 2 * κ)) =
      2 * n * (1 + s * S) := by
    dsimp [S]
    field_simp
    ring
  change s * (η x * Q s x) ≤ s * (2 * n * (1 / s + B + (2 + 2 * n) * A + 2 * κ))
    at hbtime
  rw [heq] at hbtime
  have hmono : 2 * n * (1 + s * S) ≤ 2 * n * (1 + T * S) :=
    mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hsx.1.2 hS) 1) (by positivity)
  have hbtime' : F s x ≤ 2 * n * (1 + s * S) := by
    simpa only [F, mul_assoc] using hbtime
  have hfinal : T * Q T o ≤ 2 * n * (1 + T * S) := by
    rw [← hFo]
    exact (hmaxall T ⟨hT.le, le_rfl⟩ o).trans
      (hbtime'.trans hmono)
  apply (mul_le_mul_iff_left₀ hT).mp
  calc
    Q T o * T = T * Q T o := mul_comm _ _
    _ ≤ 2 * n * (1 + T * S) := hfinal
    _ = (2 * n * (1 / T + B + (2 + 2 * n) * A + 2 * κ)) * T := by
      dsimp [S]
      field_simp
      ring

end RicciFlow.Analysis.Parabolic
