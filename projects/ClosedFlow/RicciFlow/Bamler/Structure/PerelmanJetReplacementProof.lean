/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanBracketJetChildrenProof
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity

/-! # (n2b) proved: the chart formula for `Δ` at the chart centre, and `2`-jet dependence

Child (n2b) `ChartCentreLaplacianJetStatement` of `perelmanJetLaplacian_of_children`
(`PerelmanBracketJetChildrenProof.lean`), generic Riemannian geometry.

* `exists_isOpen_contMDiffOn_two_of_contMDiffAt`: a function `C^∞` at a point is `C²` on an open
  neighbourhood of it (`∞` is not `ω`, so finite orders localize).
* `chartCentreLaplacianJet`: (n2b). No smooth replacement and no `SigmaCompactSpace` are needed:
  `laplacian_eq_chart_hessian_trace_of_contMDiffOn_two` takes `f` of class `C²` on an open set,
  and the chart Hessian at the centre is read off from the `2`-jets (`chartChristoffel_eq_jet`,
  `jet2_chartGram_invGram`, and `fderiv_clm_apply` for the iterated partial derivative).
* `laplacian_eq_of_chartJet2_eq` (shared tool (J2)): `Δ f(x)` depends only on the `2`-jet of `f`
  in the preferred chart at `x`, among functions `C^∞` at `x`.
* `exists_contMDiff_chartJet2_eq` (shared tool (J1)): a globally smooth `f'` (smooth bump times
  the quadratic Taylor polynomial in the chart, `jet2_quadratic`) with the same chart `2`-jet;
  `exists_contMDiff_chartJet2_eq_laplacian_eq` (J) adds `Δ f'(x) = Δ f(x)`.
* `perelmanBracketJetNaturality_of_n2a`: (c1) over (n2a) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- A real function `C^∞` at a point of a manifold without boundary is `C²` on an open
neighbourhood of that point. -/
theorem exists_isOpen_contMDiffOn_two_of_contMDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f U := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by decide)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f x := hf.of_le (by decide)
  obtain ⟨u, hu, huf⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by decide)).1 h2
  obtain ⟨U, hUu, hUo, hxU⟩ := mem_nhds_iff.1 hu
  exact ⟨U, hUo, hxU, huf.mono hUu⟩

/-- The second component of `jet2` against two vectors is the iterated directional derivative,
for a function whose derivative is differentiable at the point. -/
theorem jet2_snd_snd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {y : E} (hF : DifferentiableAt ℝ (fderiv ℝ F) y) (u v : E) :
    (jet2 F y).2.2 u v = fderiv ℝ (fun z => fderiv ℝ F z v) y u := by
  rw [fderiv_clm_apply hF (differentiableAt_const v), fderiv_const_apply]
  simp [jet2]

/-- **(n2b) proved.** The chart formula for `Δ f` at the centre of the preferred chart, for `f`
smooth at the point only. -/
theorem chartCentreLaplacianJet.{v, w} : ChartCentreLaplacianJetStatement.{v, w} := by
  intro E _ _ _ M _ _ _ _ g f x hf
  obtain ⟨U, hUo, hxU, hfU⟩ := exists_isOpen_contMDiffOn_two_of_contMDiffAt hf
  set y := extChartAt 𝓘(ℝ, E) x x with hy
  have hT : IsOpen (extChartAt 𝓘(ℝ, E) x).target := isOpen_extChartAt_target x
  have hmem : y ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hG : DifferentiableAt ℝ (chartGramPi g x) y :=
    (contDiffAt_pi.2 fun l => contDiffAt_pi.2 fun m =>
      (chartGramOnE_contDiffOn g x l m).contDiffAt (hT.mem_nhds hmem)).differentiableAt
      (by simp)
  have hF : ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) y := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x).symm y :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (hT.mem_nhds hmem)
    have hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ((extChartAt 𝓘(ℝ, E) x).symm y) := by
      rwa [hy, extChartAt_to_inv]
    exact (hf'.comp y hsymm).contDiffAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)) y :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x hUo hfU hxU
    (mem_chart_source E x)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [jet2_chartGram_invGram g x y i j, chartInvGramOnE_def, hy, extChartAt_to_inv,
    chartHessianTensor_def, jet2_snd_snd_apply hDF]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chartChristoffel_eq_jet g x hG i j k]
  rfl

/-- **(J2) `Δ f(x)` depends only on the chart `2`-jet of `f` at `x`** (generic): two functions
smooth at `x` with the same `2`-jet at the centre of the preferred chart at `x` have the same
Laplacian at `x`. -/
theorem laplacian_eq_of_chartJet2_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f h : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h x)
    (hjet : jet2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
      jet2 (h ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)) :
    laplacian (LeviCivita g) g f x = laplacian (LeviCivita g) g h x := by
  rw [chartCentreLaplacianJet g f x hf, chartCentreLaplacianJet g h x hh, hjet]

/-- The quadratic polynomial `z ↦ a + L (z - y) + ½ B (z - y) (z - y)` with `B` symmetric has
`2`-jet `(a, L, B)` at `y`. -/
theorem jet2_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) (hB : ∀ u v, B u v = B v u) :
    jet2 (fun z => a + L (z - y) + (1 / 2 : ℝ) * B (z - y) (z - y)) y = (a, L, B) := by
  have hs (z : E) : HasFDerivAt (fun z : E => z - y) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const y
  have hBz (z : E) : HasFDerivAt (fun z => B (z - y)) B z := by
    have h := B.hasFDerivAt.comp z (hs z)
    rwa [ContinuousLinearMap.comp_id] at h
  have hBf (z : E) : HasFDerivAt (fun z => B.flip (z - y)) B.flip z := by
    have h := B.flip.hasFDerivAt.comp z (hs z)
    rwa [ContinuousLinearMap.comp_id] at h
  have hL (z : E) : HasFDerivAt (fun z => L (z - y)) L z := by
    have h := L.hasFDerivAt.comp z (hs z)
    rwa [ContinuousLinearMap.comp_id] at h
  have hd : fderiv ℝ (fun z => a + L (z - y) + (1 / 2 : ℝ) * B (z - y) (z - y)) =
      fun z => L + (1 / 2 : ℝ) • (B (z - y) + B.flip (z - y)) := by
    funext z
    have hq := ((hL z).const_add a).add (((hBz z).clm_apply (hs z)).const_mul (1 / 2 : ℝ))
    rw [ContinuousLinearMap.comp_id] at hq
    exact hq.fderiv
  have h2 : HasFDerivAt (fun z => L + (1 / 2 : ℝ) • (B (z - y) + B.flip (z - y)))
      ((1 / 2 : ℝ) • (B + B.flip)) y :=
    (((hBz y).add (hBf y)).const_smul (1 / 2 : ℝ)).const_add L
  simp only [jet2, hd, h2.fderiv, sub_self, map_zero, mul_zero, add_zero, smul_zero]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext u v
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hB v u]
  ring

/-- **(J1) Jet replacement** (generic): a real function `C^∞` at `x` agrees to second order at
the centre of the preferred chart at `x` with a globally smooth function (a smooth bump times the
quadratic Taylor polynomial of `f` in the chart). -/
theorem exists_contMDiff_chartJet2_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ f' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f' ∧
      jet2 (f' ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
        jet2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have hT : IsOpen (extChartAt 𝓘(ℝ, E) x).target := isOpen_extChartAt_target x
  have hmem : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    mem_extChartAt_target x
  have hF : ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x).symm
        (extChartAt 𝓘(ℝ, E) x x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (hT.mem_nhds hmem)
    have hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f
        ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x)) := by
      rwa [extChartAt_to_inv]
    exact (hf'.comp _ hsymm).contDiffAt
  have hsym := hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  let y := extChartAt 𝓘(ℝ, E) x x
  let F := f ∘ (extChartAt 𝓘(ℝ, E) x).symm
  let P : E → ℝ := fun z =>
    F y + fderiv ℝ F y (z - y) + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) y (z - y) (z - y)
  have hP : ContDiff ℝ ∞ P := by
    have hs : ContDiff ℝ ∞ (fun z : E => z - y) := contDiff_id.sub contDiff_const
    exact (contDiff_const.add ((fderiv ℝ F y).contDiff.comp hs)).add (contDiff_const.mul
      (((fderiv ℝ (fderiv ℝ F) y).contDiff.comp hs).clm_apply hs))
  let ψ : SmoothBumpFunction 𝓘(ℝ, E) x := Classical.arbitrary _
  refine ⟨fun p => ψ p • P (extChartAt 𝓘(ℝ, E) x p),
    ψ.contMDiff_smul (hP.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt), ?_⟩
  have ht := (continuousAt_extChartAt_symm'' hmem).tendsto
  rw [extChartAt_to_inv] at ht
  have hev : (fun p => ψ p • P (extChartAt 𝓘(ℝ, E) x p)) ∘ (extChartAt 𝓘(ℝ, E) x).symm
      =ᶠ[𝓝 y] P := by
    filter_upwards [ht.eventually ψ.eventuallyEq_one, hT.mem_nhds hmem] with z hz1 hz2
    simp only [Function.comp_apply, hz1, Pi.one_apply, one_smul,
      (extChartAt 𝓘(ℝ, E) x).right_inv hz2]
  rw [jet2_congr_of_eventuallyEq hev, jet2_quadratic _ _ _ _ hsym]
  rfl

/-- **(J) Laplacian jet replacement** (generic): for `f` smooth at `x` there is a globally smooth
`f'` with the same `2`-jet at the centre of the preferred chart at `x` and `Δ f'(x) = Δ f(x)`. -/
theorem exists_contMDiff_chartJet2_eq_laplacian_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ f' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f' ∧
      jet2 (f' ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
        jet2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) ∧
      laplacian (LeviCivita g) g f' x = laplacian (LeviCivita g) g f x := by
  obtain ⟨f', hf', hjet⟩ := exists_contMDiff_chartJet2_eq hf
  exact ⟨f', hf', hjet, laplacian_eq_of_chartJet2_eq g hf'.contMDiffAt hf hjet⟩

/-- **(c1) over (n2a) only**: (n1) and (n2b) are proved. -/
theorem perelmanBracketJetNaturality_of_n2a.{v, w}
    (hn2a : LaplacianLocalPullAtStatement.{0, 0, v, w}) :
    PerelmanBracketJetNaturalityStatement.{v, w} :=
  perelmanBracketJetNaturality_of_n2Children hn2a chartCentreLaplacianJet

end RicciFlow.Bamler.Structure
