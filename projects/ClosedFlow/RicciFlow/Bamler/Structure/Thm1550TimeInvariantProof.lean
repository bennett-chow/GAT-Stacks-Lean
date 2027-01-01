/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550SubseqLimitGenSplit

/-! # (L-h1) proved; (L-t) `Thm1550TimeInvariantStatement k` over the limit heat equation

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345; (i)–(iii) "the identities are clear",
proof 5346–5360).

* (L-h1) `UnitGradientHessianDimOneStatement` (`LimitRowThm1550SubseqLimitGenSplit`) is
  **proved** (`unitGradientHessianDimOne`): `|∇f|² ≡ 1` and metric compatibility of the
  Levi-Civita connection give `∇²f(v, ∇f) = g(∇_v ∇f, ∇f) = ½ v(|∇f|²) = 0`, and in dimension one
  the nonzero `∇f` spans every tangent space.
* (L-t) `Thm1550TimeInvariantStatement k` (`Thm1550Full`) is proved over one child,
  (L-t1) `Thm1550LimitHeatEquationStatement k`: the space-time limit `y∞` satisfies the heat
  equation `∂_σ y∞ = Δ_{g_σ} y∞` at regular chart points of the window. The glue
  (`thm1550TimeInvariant_of_heatEquation`): every point of a chart slice at an interior chart time
  is regular, so the whole slice lies in `ℛ_{(a,0)}`; there `y∞` is smooth
  (`Thm1550Converges`) and `∇²y∞ = 0` (`Thm1550Hessian`), so `Δ y∞ = tr_g ∇²y∞ = 0`
  (`lap_eq_hess_on`), and `∂_σ y∞ = 0`.
* Corollaries: (b-lines-Gen) and the `n = 4` (b-lines) over (L-c) and (L-t1).

No hypothesis here is `hstar`, B1 or `NashRowOriginalRadius*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (L-h1) -/

/-- **(L-h1) proved: a unit-gradient function on a 1-manifold has zero Hessian.** -/
theorem unitGradientHessianDimOne : UnitGradientHessianDimOneStatement.{u} := by
  intro d N _ _ _ _ _ g f hd hf hunit z
  subst hd
  have hgrad : ∀ x, gradientFun g f x = gradFun g f x := fun _ => rfl
  have hat : MDiffAt (T% (fun b => gradFun g f b)) z :=
    (gradFun_contMDiff_total_section g hf z).mdifferentiableAt (by simp)
  have hconst : (fun b => g.inner b (gradFun g f b) (gradFun g f b)) = fun _ => (1 : ℝ) := by
    funext b
    rw [← hgrad]
    exact hunit b
  have horth : ∀ v : TangentSpace (𝓡 1) z,
      g.inner z ((LeviCivita g).toFun (fun b => gradFun g f b) z v) (gradFun g f z) = 0 := by
    intro v
    have hmc := (LeviCivita_isMetricCompatible g).apply hat hat v
    rw [hconst, mfderiv_const] at hmc
    have hsum : g.inner z ((LeviCivita g).toFun (gradFun g f) z v) (gradFun g f z) +
        g.inner z (gradFun g f z) ((LeviCivita g).toFun (gradFun g f) z v) = 0 := hmc.symm
    have hsy := g.symm z (gradFun g f z) ((LeviCivita g).toFun (gradFun g f) z v)
    have h : g.inner z ((LeviCivita g).toFun (gradFun g f) z v) (gradFun g f z) = 0 := by
      linarith
    exact h
  have hne : gradFun g f z ≠ 0 := by
    intro h0
    have h1 := hunit z
    rw [hgrad, h0, map_zero] at h1
    exact zero_ne_one h1
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 :=
    finrank_euclideanSpace_fin
  have hspan := (finrank_eq_one_iff_of_nonzero' _ hne).1 hfin
  ext m
  have hv : vec2 (m 0) (m 1) = m := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hv, hessTensorAt_apply, hessFun_eq_cov_grad g hf]
  obtain ⟨c, hc⟩ := hspan (m 1)
  rw [← hc, map_smul, horth, smul_zero]
  rfl

/-! ## (L-t) -/

variable (E) in
/-- **Child (L-t1): the space-time limit solves the heat equation** on the regular part of the
window. Along any subsequence with a space-time limit (`Thm1550Converges`), at every point
`c(p, s) ∈ ℛ_{(a,0)}` of a regular chart with `s` an interior chart time, the chart read
`σ ↦ y∞_l(c(p, σ))` has derivative `Δ_{g_s} (y∞_l ∘ c(·, s))(p)` at `σ = s`.

*Why true* (TeX 5346–5348, "standard local derivative estimates"; the docstring of
`Thm1550TimeInvariantStatement`): in the chart read `Fᵢ(σ, q) = yⁱ(Tᵢ + σ, Ψᵢ(σ, q))` through the
glued maps `D`, `∂_σ Fᵢ = (∂_t yⁱ)(Ψᵢ) + dyⁱ(∂_σ Ψᵢ)`; the strong splitting maps solve
`∂_t yⁱ = Δ yⁱ` on `[Tᵢ - εᵢ⁻¹, Tᵢ]`, which eventually contains the window; the second term
tends to `0` since `ψᵢ^* ∂_t → ∂_t` (field of `D`) and `|∇yⁱ|` is locally bounded; and
`ψᵢ^* gᵢ → g` with the joint `C^∞` convergence of `Thm1550Converges` passes `∂_σ Fᵢ` and
`Δ_{ψᵢ^* gᵢ} Fᵢ` to the limit.
*Paper check.* `k = 0`: vacuous in `l`. Flat `ℝⁿ` rows, linear `yⁱ`, `D.map = id`: `y∞` is
linear and constant in time, `∂_σ y∞ = 0 = Δ y∞`. Not vacuous (flat rows satisfy the hypotheses).
*Size.* 300–500 (chart chain rule for `Fᵢ`, the time-vector field of `D`, the Laplacian of the
pulled-back metrics on compacta, and the limit of derivatives under `C¹` convergence; split
first). -/
def Thm1550LimitHeatEquationStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ thm1550Reg R.flow a → ∀ l : Fin k,
        HasDerivAt (fun σ => c.chartValue (yinf l) σ p)
          (laplacian (LeviCivita (c.metric s)) (c.metric s)
            (fun q => yinf l (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) p) s

/-- **(L-t) over (L-t1).** -/
theorem thm1550TimeInvariant_of_heatEquation {k : ℕ}
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E k) :
    Thm1550TimeInvariantStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c s hs p hp l
  have hs' : s ∈ c.times := interior_subset hs
  have hpts : ∀ q, c.toSpaceTime (q, ⟨s, hs'⟩) ∈ thm1550Reg R.flow a := fun q =>
    ⟨⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs), _, rfl⟩, hp.2.1, hp.2.2⟩
  obtain ⟨hsm, -⟩ := hconv.2 c s hs' hpts
  have hH := hhess c s hs' hpts l p
  have h0 := metricTracePair0SAt_smul (c.metric s) (0 : ℝ)
    (hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs'⟩))) p)
  rw [zero_smul, zero_mul] at h0
  have hlap : laplacian (LeviCivita (c.metric s)) (c.metric s)
      (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs'⟩))) p = 0 := by
    rw [lap_eq_hess_on (c.metric s) isOpen_univ (hsm l).contMDiffOn (mem_univ p), hH]
    exact h0
  have hd := hHeat Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs p
    hp l
  rw [hlap] at hd
  exact hd.deriv

/-! ## Corollaries -/

/-- **(b-lines-Gen) over (L-c) and (L-t1)**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_compactness_heatEquation {n k : ℕ}
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E k)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_thm1550Children hC unitGradientHessianDimOne
    (thm1550TimeInvariant_of_heatEquation hHeat)

/-- **(b-lines) at `n = 4` over (L-c) and (L-t1) at `k = 2`.** -/
theorem limitRowTiedLinesOfTie_of_compactness_heatEquation
    (hC : LimitRowThm1550SubseqCompactnessStatement.{u} E 2)
    (hHeat : Thm1550LimitHeatEquationStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_thm1550Children hC unitGradientHessianDimOne
    (thm1550TimeInvariant_of_heatEquation hHeat)

end RicciFlow.Bamler.Structure
