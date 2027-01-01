/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesProof
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import Mathlib.Topology.Instances.Matrix

/-! # The slice identities are closed in time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7138 ("the derivatives of `y` are
continuous on `ℛ`"). We prove the frozen generic `ChartSliceIdentitiesLimitStatement` of
`RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesProof` (child 7a-2(ii)).

Fix a point `q` and work in the chart `φ = extChartAt q` at `q`, with `y₀ = φ q`. The library
gradient pairing and Hessian at `q` are finite sums of products of

* the inverse chart Gram matrix `G(s)⁻¹` at `q`;
* the first and second coordinate derivatives at `y₀` of `Ψ_a(φ⁻¹ ·, s)`;
* the first coordinate derivatives at `y₀` of the chart Gram entries of `g_s`

(`inner_gradientFun_eq_chartGradientBilin_of_mem_source`, `hessFun_apply`,
`chartHessianTensor_def`, `chartChristoffel_def`). The map `(s, y) ↦ Ψ_a(φ⁻¹ y, s)` is smooth
near `(s₀, y₀)` by joint smoothness of `Ψ`, and `(s, y) ↦ G(s)(φ⁻¹ y)` is smooth there by the
local smooth extendibility of the Ricci flow (`MetricFamilyLocallySmoothOn.contMDiffOn`,
`chartGramOnE_joint_contDiffOn`). Spatial derivatives of a jointly smooth function at a fixed
point are continuous in the parameter (`ContDiffAt.fderiv`), and so is the matrix inverse at an
invertible matrix. So both expressions are continuous in `s` at `s₀`; they are constant on
`(s₀ - ε, s₀)`, and their left limits give the identities at `s₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (vec2 chartGramOnE_joint_contDiffOn)
open DifferentialGeometry.Geometry.Connection (hessTensorAt hessTensorAt_apply)
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix chartGramMatrix_posDef
  chartModelBasis partialDeriv scalarOnE)
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure
namespace ChartSliceIdentitiesLimit

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial directional derivative of a jointly `C^n` function of `(s, y)` is jointly
`C^m`, for `m + 1 ≤ n`. -/
theorem contDiffAt_partial {G : ℝ × E → ℝ} {p₀ : ℝ × E} {m n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n G p₀) (hmn : m + 1 ≤ n) (v : E) :
    ContDiffAt ℝ m (fun p : ℝ × E => fderiv ℝ (fun y => G (p.1, y)) p.2 v) p₀ := by
  have hL : ContDiff ℝ n fun z : (ℝ × E) × E => (z.1.1, z.2) := by fun_prop
  have hf : ContDiffAt ℝ n (Function.uncurry fun (p : ℝ × E) (y : E) => G (p.1, y))
      (p₀, p₀.2) := hG.comp (p₀, p₀.2) hL.contDiffAt
  exact (hf.fderiv (g := Prod.snd) contDiffAt_snd hmn).clm_apply contDiffAt_const

/-- A spatial directional derivative at a fixed point of a jointly `C¹` function is continuous
in the parameter. -/
theorem continuousAt_partial {G : ℝ × E → ℝ} {s₀ : ℝ} {y₀ : E} {n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n G (s₀, y₀)) (hn : 1 ≤ n) (v : E) :
    ContinuousAt (fun s => fderiv ℝ (fun y => G (s, y)) y₀ v) s₀ := by
  have h := (contDiffAt_partial hG (m := 0) (by simpa using hn) v).continuousAt
  exact ContinuousAt.comp (g := fun p : ℝ × E => fderiv ℝ (fun y => G (p.1, y)) p.2 v)
    (f := fun s : ℝ => (s, y₀)) (x := s₀) h (by fun_prop)

/-- A second spatial directional derivative at a fixed point of a jointly smooth function is
continuous in the parameter. -/
theorem continuousAt_partial_partial {G : ℝ × E → ℝ} {s₀ : ℝ} {y₀ : E}
    (hG : ContDiffAt ℝ ∞ G (s₀, y₀)) (v w : E) :
    ContinuousAt (fun s => fderiv ℝ (fun y => fderiv ℝ (fun y' => G (s, y')) y w) y₀ v) s₀ :=
  continuousAt_partial (G := fun p : ℝ × E => fderiv ℝ (fun y => G (p.1, y)) p.2 w)
    (contDiffAt_partial hG (m := 1) (by simp) w) le_rfl v

end Calculus

/-- Finite sums of functions continuous at a point are continuous there. -/
theorem continuousAt_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ S, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ S, f i y) x :=
  tendsto_finsetSum S h

/-- A function continuous at `s₀` and equal to `c` on `(s₀ - ε, s₀)` takes the value `c`
at `s₀`. -/
theorem eq_of_continuousAt_of_left {f : ℝ → ℝ} {s₀ ε c : ℝ} (hε : 0 < ε)
    (hf : ContinuousAt f s₀) (h : ∀ s ∈ Ioo (s₀ - ε) s₀, f s = c) : f s₀ = c := by
  have h1 : Tendsto f (𝓝[<] s₀) (𝓝 (f s₀)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[<] s₀) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show s₀ - ε < s₀ by linarith)] with s hs
    exact (h s hs).symm
  exact tendsto_nhds_unique h1 h2

end ChartSliceIdentitiesLimit

open ChartSliceIdentitiesLimit in
/-- **Child 7a-2(ii): the slice identities are closed in time.** Along a smooth Ricci flow, if
the slices of a jointly smooth `Ψ` have orthonormal gradients and vanishing Hessians at every
time of `(s₀ - ε, s₀)`, they do at `s₀`. -/
theorem chartSliceIdentitiesLimit : ChartSliceIdentitiesLimitStatement.{u} := by
  intro d _ N _ _ _ _ _ g J hRF k Ψ s₀ ε hε hsub hΨ hid
  have hs₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hLS := hRF.locallySmooth (s₀ - ε) (hsub ⟨le_rfl, by linarith⟩) (s₀ + ε)
    (hsub ⟨by linarith, le_rfl⟩) (by linarith)
  -- the chart Gram entries are jointly smooth near `(s₀, φ q)`
  have hgram : ∀ (q : N) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => chartGramOnE (g p.1) q i j p.2)
        (s₀, extChartAt (𝓡 d) q q) := fun q i j =>
    (chartGramOnE_joint_contDiffOn g (Ioo (s₀ - ε) (s₀ + ε))
      (hLS.contMDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl)) q i j).contDiffAt
      ((isOpen_Ioo.prod (isOpen_extChartAt_target q)).mem_nhds
        ⟨hs₀, mem_extChartAt_target q⟩)
  -- the functions are jointly smooth near `(s₀, φ q)` in the chart
  have hpsi : ∀ (q : N) (a : Fin k), ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Ψ a ((extChartAt (𝓡 d) q).symm p.2) p.1)
      (s₀, extChartAt (𝓡 d) q q) := by
    intro q a
    have h1 : ContMDiffAt ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a)) (q, s₀) :=
      (hΨ a).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ q, hs₀⟩)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ((extChartAt (𝓡 d) q).symm p.2, p.1))
        (s₀, extChartAt (𝓡 d) q q) :=
      (((contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds
        (mem_extChartAt_target q))).comp (s₀, extChartAt (𝓡 d) q q) contMDiffAt_snd).prodMk
        contMDiffAt_fst
    have h3 := h1.comp_of_eq h2 (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffAt
  -- continuity of the inverse chart Gram matrix at `q`
  have hinv : ∀ (q : N) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContinuousAt (fun s => chartInvGramMatrix (g s) q q i j) s₀ := by
    intro q
    have hm : ContinuousAt (fun s => chartGramMatrix (g s) q q) s₀ := by
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      have h := ContinuousAt.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          chartGramOnE (g p.1) q i j p.2) (f := fun s : ℝ => (s, extChartAt (𝓡 d) q q))
        (x := s₀) (hgram q i j).continuousAt (by fun_prop)
      refine h.congr (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, chartGramOnE_def, extChartAt_to_inv]
    have hdet : (chartGramMatrix (g s₀) q q).det ≠ 0 :=
      (chartGramMatrix_posDef (g s₀) q (mem_baseSet_trivializationAt
        (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) q)).det_pos.ne'
    have hR : ContinuousAt Ring.inverse (chartGramMatrix (g s₀) q q).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    have hi := ContinuousAt.comp (g := Inv.inv) (f := fun s => chartGramMatrix (g s) q q)
      (x := s₀) (continuousAt_matrix_inv _ hR) hm
    intro i j
    exact continuousAt_pi.1 (continuousAt_pi.1 hi i) j
  -- continuity of the coordinate derivatives
  have hd1 : ∀ (q : N) (a : Fin k) (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContinuousAt (fun s => partialDeriv i (scalarOnE (I := 𝓡 d) q (fun q' => Ψ a q' s))
        (extChartAt (𝓡 d) q q)) s₀ :=
    fun q a i => continuousAt_partial (hpsi q a) (by simp) _
  have hd2 : ∀ (q : N) (a : Fin k) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContinuousAt (fun s => partialDeriv i (partialDeriv j
        (scalarOnE (I := 𝓡 d) q (fun q' => Ψ a q' s))) (extChartAt (𝓡 d) q q)) s₀ :=
    fun q a i j => continuousAt_partial_partial (hpsi q a) _ _
  have hdg : ∀ (q : N) (i l j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContinuousAt (fun s => partialDeriv i (chartGramOnE (g s) q l j)
        (extChartAt (𝓡 d) q q)) s₀ :=
    fun q i l j => continuousAt_partial (hgram q l j) (by simp) _
  refine ⟨fun a b q => ?_, fun a q => ?_⟩
  · have hF : ∀ s, (g s).inner q (gradientFun (g s) (fun q' => Ψ a q' s) q)
        (gradientFun (g s) (fun q' => Ψ b q' s) q) = ∑ i, ∑ j, chartInvGramMatrix (g s) q q i j *
          partialDeriv j (scalarOnE (I := 𝓡 d) q (fun q' => Ψ a q' s)) (extChartAt (𝓡 d) q q) *
          partialDeriv i (scalarOnE (I := 𝓡 d) q (fun q' => Ψ b q' s))
            (extChartAt (𝓡 d) q q) := by
      intro s
      rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source (g s) q _ _
        (mem_chart_source _ q), chartGradientBilin_apply]
      rfl
    have hc : ContinuousAt (fun s => (g s).inner q (gradientFun (g s) (fun q' => Ψ a q' s) q)
        (gradientFun (g s) (fun q' => Ψ b q' s) q)) s₀ := by
      simp only [hF]
      exact continuousAt_sum _ fun i _ => continuousAt_sum _ fun j _ =>
        ((hinv q i j).mul (hd1 q a j)).mul (hd1 q b i)
    exact eq_of_continuousAt_of_left hε hc fun s hs => (hid s hs).1 a b q
  · ext V
    have hv : vec2 (V 0) (V 1) = V := by
      ext i
      fin_cases i <;> simp [vec2]
    rw [← hv, hessTensorAt_apply, Tensor0SSpace.zero_apply]
    have hc : ContinuousAt (fun s => hessFun (g s) (fun q' => Ψ a q' s) q (V 0) (V 1)) s₀ := by
      simp only [hessFun_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def,
        chartChristoffel_def, extChartAt_to_inv]
      exact continuousAt_sum _ fun i _ => continuousAt_sum _ fun j _ =>
        continuousAt_const.mul ((hd2 q a i j).sub (continuousAt_sum _ fun l _ =>
          (continuousAt_const.mul (continuousAt_sum _ fun m _ => (hinv q l m).mul
            (((hdg q i m j).add (hdg q j m i)).sub (hdg q m i j)))).mul (hd1 q a l)))
    refine eq_of_continuousAt_of_left hε hc fun s hs => ?_
    rw [← hessTensorAt_apply, (hid s hs).2 a q, Tensor0SSpace.zero_apply]

end RicciFlow.Bamler.Structure
