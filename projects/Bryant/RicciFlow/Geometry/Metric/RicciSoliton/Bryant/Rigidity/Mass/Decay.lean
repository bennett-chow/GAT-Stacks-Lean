/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.TransformDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Coordinates

/-! # All-order decay of the transformed metric coefficients -/

open Set Filter Manifold
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- Differential of the end reparametrization in one vector slot and Cartesian component. -/
def jacobianEntry (ψ : Euc 4 → Euc 4) (v : Euc 4) (i : Fin 4) (y : Euc 4) :=
  (fderiv ℝ ψ y v) i

private def entryMap (v : Euc 4) (i : Fin 4) : (Euc 4 →L[ℝ] Euc 4) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp ((ContinuousLinearMap.apply ℝ (Euc 4)) v)

theorem jacobianEntry_smooth {ψ : Euc 4 → Euc 4} {U : Set (Euc 4)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (v : Euc 4) (i : Fin 4) :
    ContDiffOn ℝ ∞ (jacobianEntry ψ v i) U :=
  (entryMap v i).contDiff.comp_contDiffOn (hψ.fderiv_of_isOpen hU (by simp))

theorem jacobianEntry_polynomial {ψ : Euc 4 → Euc 4} {U : Set (Euc 4)} (hU : IsOpen U)
    (hUtail : U ∈ L∞) (hψ : ContDiffOn ℝ ∞ ψ U) (hg : PolynomialJetGrowth ψ)
    (v : Euc 4) (i : Fin 4) : PolynomialJetGrowth (jacobianEntry ψ v i) :=
  hg.fderiv.comp_linear_left (entryMap v i) hU hUtail (hψ.fderiv_of_isOpen hU (by simp))

/-- The model shell form is smooth on an actual positive-potential exterior. -/
theorem contDiffOn_shellForm {B b : ℝ → ℝ} {c s₀ : ℝ} (hs : 0 < s₀) (hc : 0 < s₀ + c)
    (hB : ContDiffOn ℝ ∞ B (Ioi 0)) (hb : ContDiffOn ℝ ∞ b (Ioi 0)) (hlt : ∀ z > 0, B z < 1)
    (v w : Euc 4) : ContDiffOn ℝ ∞ (fun x => shellForm B b c x v w) {x | s₀ < ‖x‖} := by
  intro x hx
  have hnx : 0 < ‖x‖ := hs.trans hx
  have hz : 0 < ‖x‖ + c := lt_trans hc (add_lt_add_left (show s₀ < ‖x‖ from hx) c)
  have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hnx)
  have hr := hn.add (contDiffAt_const (c := c))
  have hBp := (hB.contDiffAt (isOpen_Ioi.mem_nhds hz)).comp x hr
  have hbp := (hb.contDiffAt (isOpen_Ioi.mem_nhds hz)).comp x hr
  have hν : ContDiffAt ℝ ∞ (fun y : Euc 4 => ‖y‖⁻¹ • y) x :=
    (hn.inv hnx.ne').smul contDiffAt_id
  have hVr := (hν.inner ℝ (contDiffAt_const (c := v))).mul
    (hν.inner ℝ (contDiffAt_const (c := w)))
  exact (((contDiffAt_const.sub hBp).inv (sub_pos.mpr (hlt _ hz)).ne').mul hVr |>.add
    (((hbp.div hn hnx.ne').pow 2).mul (contDiffAt_const.sub hVr))).contDiffWithinAt

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M}

/-- Rapid decay of the transformed error, in the metric on the actual composite chart.
The polynomial bounds are on the change of radius and its squared conformal multiplier.
All derivatives of the original scalar component errors are those of the exact shell chart. -/
theorem rapidJetDecay_chartForm_defect
    (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (ψ : PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞) (hU : ψ.source ∈ L∞)
    (hmap : MapsTo ψ ψ.source e.source)
    {h : M → ℝ} (hh : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ h) (B b : ℝ → ℝ) (c : ℝ)
    (hG : ∀ v w, ShellJetDecay (fun x => chartForm g e x v w - shellForm B b c x v w))
    (hS : ∀ v w, ContDiffOn ℝ ∞ (fun x => shellForm B b c x v w) e.source)
    {ρ : ℝ → ℝ} (hρpos : ∀ᶠ s in atTop, 0 < ρ s)
    (hlog : Tendsto (fun s => Real.log (ρ s) / s) atTop (𝓝 0))
    (hψlim : Tendsto (fun y => ‖ψ y‖) L∞ atTop) (hinv : ∀ᶠ y in L∞, ρ ‖ψ y‖ = ‖y‖)
    (hψgrow : PolynomialJetGrowth (ψ : Euc 4 → Euc 4)) {u : Euc 4 → ℝ}
    (hu : ContDiffOn ℝ ∞ u ψ.source) (hup : PolynomialJetGrowth u)
    (hueq : ∀ y ∈ ψ.source, u y = Real.exp (2 * h (e (ψ y))))
    (hflat : ∀ y ∈ ψ.source, ∀ v w : Euc 4,
      u y * shellForm B b c (ψ y) (fderiv ℝ (ψ : Euc 4 → Euc 4) y v)
        (fderiv ℝ (ψ : Euc 4 → Euc 4) y w) = inner ℝ v w) (v w : Euc 4) :
    RapidJetDecay (fun y => chartForm (conformalMetricOfContDiff g h hh) (ψ.trans e) y v w -
      inner ℝ v w) := by
  let A := jacobianEntry (ψ : Euc 4 → Euc 4)
  let W := fun (i j : Fin 4) (y : Euc 4) => u y * A v i y * A w j y
  let G := fun (i j : Fin 4) (x : Euc 4) =>
    chartForm g e x (coordinateAxis i) (coordinateAxis j) -
      shellForm B b c x (coordinateAxis i) (coordinateAxis j)
  have hψ := ψ.contMDiffOn_toFun.contDiffOn
  have hA (v i) := jacobianEntry_smooth ψ.open_source hψ v i
  have hpA (v i) := jacobianEntry_polynomial ψ.open_source hU hψ hψgrow v i
  have hw (i j) : ContDiffOn ℝ ∞ (W i j) ψ.source := (hu.mul (hA v i)).mul (hA w j)
  have hpw (i j) : PolynomialJetGrowth (W i j) :=
    (hup.smul_on ψ.open_source hU hu (hA v i) (hpA v i)).smul_on ψ.open_source hU
      (hu.mul (hA v i)) (hA w j) (hpA w j)
  have hg (i j) : ContDiffOn ℝ ∞ (G i j) e.source := (contDiffOn_chartForm e _ _).sub (hS _ _)
  have hR (i j) : RapidJetDecay (fun y => W i j y * G i j (ψ y)) :=
    rapidJetDecay_mul_comp ψ.open_source e.open_source hU hψ (hw i j) (hg i j) hmap hψgrow
      (hpw i j) ((hG _ _).along_radius hρpos hlog hψlim hinv)
  have hds (i j) : ContDiffOn ℝ ∞ (fun y => W i j y * G i j (ψ y)) ψ.source :=
    (hw i j).mul ((hg i j).comp hψ hmap)
  apply (rapidJetDecay_sum Finset.univ ψ.open_source hU
    (fun i _ => ContDiffOn.sum (fun j _ => hds i j)) (fun i _ =>
      rapidJetDecay_sum Finset.univ ψ.open_source hU (fun j _ => hds i j)
        (fun j _ => hR i j))).congr
  filter_upwards [hU] with y hy
  have he := chartForm_defect_sum (g := g) e ψ hh B b c hy (hmap hy) v w
    (by rw [← hueq y hy]; exact hflat y hy v w)
  simpa only [W, A, G, jacobianEntry, hueq y hy] using he.symm

end BryantBlueprint
