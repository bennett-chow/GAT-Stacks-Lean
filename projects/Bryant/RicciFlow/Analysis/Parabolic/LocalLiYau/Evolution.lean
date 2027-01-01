/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Basic

/-! # Actual parameterized logarithmic heat evolution -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.Harnack
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The parameterized logarithmic heat quantity has the actual drift-Bochner
identity. Curvature is not bounded here, so the next consumer may use a bound
only at its evaluation point. -/
theorem liYauQuantityWithParameter_evolution_identity
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M) (α : ℝ)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    deriv (fun s => liYauQuantityWithParameter g α (fun τ y => Real.log (u τ y)) s x) t -
      laplacian (LeviCivita g) g
        (fun y => liYauQuantityWithParameter g α (fun τ z => Real.log (u τ z)) t y) x =
    2 * g.inner x (gradientFun g (fun y => Real.log (u t y)) x)
      (gradientFun g
        (fun y => liYauQuantityWithParameter g α (fun τ z => Real.log (u τ z)) t y) x) -
      2 * chartHessFrobeniusSq g (fun y => Real.log (u t y)) x -
      2 * ricciTensor g x (gradientFun g (fun y => Real.log (u t y)) x)
        (gradientFun g (fun y => Real.log (u t y)) x) := by
  let f : ℝ → M → ℝ := fun τ y => Real.log (u τ y)
  let Q := liYauQuantity g f
  let N : ℝ → M → ℝ := fun s y => g.inner y
    (gradientFun g (f s) y) (gradientFun g (f s) y)
  have hlog (s : ℝ) (hs : s ∈ D.carrier) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) :=
    DifferentialGeometry.Analysis.Parabolic.Moser.contMDiff_log_of_pos_slice
      (hslice s hs) (hpos s hs)
  have hqOn := liYauQuantity_contMDiff g u hu hslice hpos
  have hQ (s : ℝ) (hs : s ∈ D.regular) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q s) := by
    intro y
    exact (hqOn.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds
      ⟨hs, mem_univ y⟩)).comp (x := y) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hN (s : ℝ) (hs : s ∈ D.regular) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (N s) := by
    exact normGradSqFun_contMDiff g (hlog s (D.regular_subset hs))
  have hpd (s : ℝ) (hs : s ∈ D.regular) (y : M) :
      HasDerivAt (fun τ => u τ y) (ΔG g ⟨u s, hslice s (D.regular_subset hs)⟩ y) s := by
    rw [← laplacian_levi_eq g (hslice s (D.regular_subset hs)) y]
    exact hpde s hs y
  have hQI := liYauQuantity_evolution_identity g u hu hslice hlog hpos hpd hQ ht x
  have hNI := normGradSq_log_heat_evolution_identity g u hu hslice hlog hpos hpd ht x hN
  change deriv (fun s => Q s x) t - ΔG g ⟨Q t, hQ t ht⟩ x = _ at hQI
  change deriv (fun s => N s x) t - ΔG g ⟨N t, hN t ht⟩ x = _ at hNI
  rw [← laplacian_levi_eq g (hQ t ht) x] at hQI
  rw [← laplacian_levi_eq g (hN t ht) x] at hNI
  have hQt : DifferentiableAt ℝ (fun s => Q s x) t := by
    have hAt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => Q s x) t :=
      (hqOn.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ x⟩)).comp (x := t) (contMDiffAt_id.prodMk contMDiffAt_const)
    exact hAt.mdifferentiableAt (by simp) |>.differentiableAt
  have hNt : DifferentiableAt ℝ (fun s => N s x) t :=
    (normGradSq_timeDeriv_of_log_heat g u hu hpos ht x).differentiableAt
  have hid (s : ℝ) (y : M) := liYauQuantityWithParameter_eq g α f s y
  have htime : deriv (fun s => liYauQuantityWithParameter g α f s x) t =
      α * deriv (fun s => Q s x) t - (α - 1) * deriv (fun s => N s x) t := by
    have heq : (fun s => liYauQuantityWithParameter g α f s x) =
        fun s => α * Q s x - (α - 1) * N s x := funext (fun s => hid s x)
    rw [heq]
    exact ((hQt.hasDerivAt.const_mul α).sub (hNt.hasDerivAt.const_mul (α - 1))).deriv
  have hspace : (fun y => liYauQuantityWithParameter g α f t y) =
      fun y => α * Q t y - (α - 1) * N t y := funext (hid t)
  have hQm : MDifferentiable I 𝓘(ℝ, ℝ) (Q t) := (hQ t ht).mdifferentiable (by simp)
  have hNm : MDifferentiable I 𝓘(ℝ, ℝ) (N t) := (hN t ht).mdifferentiable (by simp)
  have hαQ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => α * Q t y) :=
    contMDiff_const.mul (hQ t ht)
  have hαN : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (α - 1) * N t y) :=
    contMDiff_const.mul (hN t ht)
  have hgrad : gradientFun g (fun y => liYauQuantityWithParameter g α f t y) x =
      α • gradientFun g (Q t) x - (α - 1) • gradientFun g (N t) x := by
    rw [hspace, gradientFun_sub g (hαQ.mdifferentiableAt (by simp))
      (hαN.mdifferentiableAt (by simp))]
    rw [show (fun y => α * Q t y) = α • Q t from rfl,
      show (fun y => (α - 1) * N t y) = (α - 1) • N t from rfl,
      gradientFun_const_smul g α (hQm x), gradientFun_const_smul g (α - 1) (hNm x)]
  have hlap : laplacian (LeviCivita g) g
      (fun y => liYauQuantityWithParameter g α f t y) x =
      α * laplacian (LeviCivita g) g (Q t) x -
        (α - 1) * laplacian (LeviCivita g) g (N t) x := by
    rw [hspace, laplacian_sub (LeviCivita g) g
      (hαQ.mdifferentiable (by simp)) (hαN.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt g hαQ.contMDiffAt).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g hαN.contMDiffAt).mdifferentiableAt (by simp))]
    rw [show (fun y => α * Q t y) = α • Q t from rfl,
      show (fun y => (α - 1) * N t y) = (α - 1) • N t from rfl,
      laplacian_const_smul (LeviCivita g) g α hQm
        ((gradientFun_contMDiffAt g (hQ t ht).contMDiffAt).mdifferentiableAt (by simp)),
      laplacian_const_smul (LeviCivita g) g (α - 1) hNm
        ((gradientFun_contMDiffAt g (hN t ht).contMDiffAt).mdifferentiableAt (by simp))]
  change deriv (fun s => liYauQuantityWithParameter g α f s x) t - _ = _
  rw [htime, hlap, hgrad]
  simp only [map_sub, map_smul, smul_eq_mul]
  have hvec : gradientFun g (f t) x = gradFun g (f t) x := gradient_eq_gradFun g _ _
  change deriv (fun s => Q s x) t - laplacian (LeviCivita g) g (Q t) x = _ at hQI
  change deriv (fun s => N s x) t - laplacian (LeviCivita g) g (N t) x = _ at hNI
  rw [← hvec] at hQI hNI
  linear_combination α * hQI - (α - 1) * hNI

end RicciFlow.Analysis.Parabolic
