/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ChartGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Exact
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # Bounding the actual Laplacian and tangential gradient in end coordinates -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open BryantComparison
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- A pulled-back scalar derivative evaluated on a unit vector in the actual metric.
The inverse ellipticity factor multiplies its squared coordinate norm. -/
theorem unit_differential_bound {x : Euc 4} (hx : x ∈ C.chart.source)
    {J : ℝ} (hco : ∀ z : Euc 4, ‖z‖ ^ 2 ≤ J * C.gram x z z)
    (u : C^∞⟮I₄, M; ℝ⟯) (v : TangentSpace I₄ (C.chart x)) (hv : g.inner _ v v = 1) :
    dEval u (C.chart x) v ^ 2 ≤ J * ‖fderiv ℝ (u ∘ C.chart) x‖ ^ 2 := by
  let L := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).mfderivToContinuousLinearEquiv (by simp)
  let w : Euc 4 := L.symm v
  have hw : mfderiv I₄ I₄ C.chart x w = v := L.apply_symm_apply v
  have hwJ : ‖w‖ ^ 2 ≤ J := by
    have h := hco w
    change ‖w‖ ^ 2 ≤ J * g.inner _ (mfderiv _ _ C.chart x w) (mfderiv _ _ C.chart x w) at h
    simpa only [hw, hv, mul_one] using h
  have he := mfderiv_comp_apply x (u.contMDiff.mdifferentiable (by simp) _)
    (C.chart.mdifferentiableAt (by simp) hx) w
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (u ∘ C.chart) x w = dEval u (C.chart x) (mfderiv _ _ C.chart x w) at he
  rw [hw] at he
  rw [← he]
  have hl := (fderiv ℝ (u ∘ C.chart) x).le_opNorm w
  calc
    _ = ‖fderiv ℝ (u ∘ C.chart) x w‖ ^ 2 := by simp
    _ ≤ (‖fderiv ℝ (u ∘ C.chart) x‖ * ‖w‖) ^ 2 := by gcongr
    _ = ‖w‖ ^ 2 * ‖fderiv ℝ (u ∘ C.chart) x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 600000 in
-- The local pullback trace and Hessian unfold both manifold and model-space tangent fibers.
/-- Pointwise bound for the Laplacian. The error has just two Cartesian derivatives,
and the metric enters by its inverse ellipticity and one Gram derivative. -/
theorem laplacian_bound [T2Space M] {x : Euc 4} (hx : x ∈ C.chart.source)
    {J : ℝ} (hJ : 0 ≤ J) (hco : ∀ z : Euc 4, ‖z‖ ^ 2 ≤ J * C.gram x z z)
    (u : C^∞⟮I₄, M; ℝ⟯) :
    let U := (u : M → ℝ) ∘ C.chart
    |laplacian (LeviCivita g) g u (C.chart x)| ≤ 4 * J *
      (‖fderiv ℝ (fderiv ℝ U) x‖ + ‖fderiv ℝ U x‖ * J * (3 / 2 * C.gramDerivativeNorm x)) := by
  let U := (u : M → ℝ) ∘ C.chart
  obtain ⟨h, hh⟩ := C.exists_metric_germ hx
  have hi : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I₄ y,
      h.inner y v w = g.inner (C.chart y) (mfderiv I₄ I₄ C.chart y v) (mfderiv I₄ I₄ C.chart y w) :=
    hh.mono (fun y he v w => DFunLike.congr_fun (DFunLike.congr_fun he v) w)
  have hU : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ U C.chart.source :=
    u.contMDiff.comp_contMDiffOn C.chart.contMDiffOn
  obtain ⟨V, hV, he⟩ := exists_smooth_germ C.chart.open_source hx hU
  have hL := laplacian_eq_of_partialDiffeomorph_inner h g C.chart hx hi
    (u.contMDiff.contMDiffAt.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞))
  have hL' := laplacian_congr_of_eventuallyEq (LeviCivita h) h hV.contMDiffAt
    (hU.contMDiffAt (C.chart.open_source.mem_nhds hx)) he
  obtain ⟨b, hb⟩ := exists_frame h x (by simp [Euc])
  have hL'' := laplacian_eq_sum_hessFun h V hV x b hb
  let N₁ := ‖fderiv ℝ U x‖
  let N₂ := ‖fderiv ℝ (fderiv ℝ U) x‖
  let K := N₂ + N₁ * J * (3 / 2 * C.gramDerivativeNorm x)
  have hK : 0 ≤ K := by dsimp [K, N₁, N₂]; positivity [C.gramDerivativeNorm_nonneg x]
  have hdiag (i : Fin 4) : |hessFun h V x (b i) (b i)| ≤ K * J := by
    let v : Euc 4 := b i
    have hv : ‖v‖ ^ 2 ≤ J := by
      have hg : C.gram x v v = h.inner x v v :=
        (DFunLike.congr_fun (DFunLike.congr_fun hh.eq_of_nhds v) v).symm
      have hi : h.inner x v v = 1 := by simpa [v] using hb i i
      simpa only [hg, hi, mul_one] using hco v
    let Γ : Euc 4 := (LeviCivita h) (fun _ : Euc 4 => v) x v
    have hΓ := C.connection_bound hx h hh hJ hco v v
    rw [hessFun_eq_fderiv_fderiv_sub_connection h hV.contDiff x (b i) (b i),
      he.fderiv.fderiv_eq, he.fderiv_eq]
    change |fderiv ℝ (fderiv ℝ U) x v v - fderiv ℝ U x Γ| ≤ _
    apply (abs_sub _ _).trans
    have h₂ := (fderiv ℝ (fderiv ℝ U) x).le_opNorm₂ v v
    have h₁ := ((fderiv ℝ U x).le_opNorm Γ).trans
      (mul_le_mul_of_nonneg_left hΓ (norm_nonneg _))
    calc
      _ ≤ N₂ * ‖v‖ * ‖v‖ + N₁ * (J * (3 / 2 * C.gramDerivativeNorm x * ‖v‖ * ‖v‖)) :=
        add_le_add h₂ h₁
      _ = K * ‖v‖ ^ 2 := by dsimp only [K]; ring
      _ ≤ K * J := mul_le_mul_of_nonneg_left hv hK
  change |laplacian (LeviCivita g) g u (C.chart x)| ≤ _
  rw [← hL, ← hL', hL'']
  have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin 4))).trans
    (Finset.sum_le_sum (fun i _ => hdiag i))
  change _ ≤ 4 * J * K
  apply hsum.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end BryantBlueprint.NormalEndChart
