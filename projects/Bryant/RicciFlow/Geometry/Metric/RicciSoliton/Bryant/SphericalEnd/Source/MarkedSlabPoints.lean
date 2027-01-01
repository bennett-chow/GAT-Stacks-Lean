/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedMovingJets

/-!
# Pointed cylindrical charts centered anywhere in a controlled slab

For an arbitrary sequence of points in the compact middle slabs of genuinely converging
round cylinders, extract a converging model point, use a single stereographic chart about
its angular limit, and calibrate the metric by each point's own scalar curvature.
-/

noncomputable section
open Filter Set Metric Manifold Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Manifold
open BryantLaw
namespace BryantBlueprint.MarkedRoundCylinderConvergence
open SphericalEnd
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "S" => RoundLink
local notation "I₄" => 𝓘(ℝ, Cart)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} (D : MarkedRoundCylinderConvergence g)

/-- Passing to a subsequence transports the marked whole-slab convergence itself. -/
def subsequence (σ : ℕ → ℕ) (hσ : StrictMono σ) : MarkedRoundCylinderConvergence g where
  chart := D.chart ∘ σ
  contains_slabs B hB := hσ.tendsto_atTop.eventually (D.contains_slabs B hB)
  scale := D.scale ∘ σ
  scale_pos n := D.scale_pos (σ n)
  scale_zero := D.scale_zero.comp hσ.tendsto_atTop
  angle := D.angle
  linkScale := D.linkScale
  linkScale_pos := D.linkScale_pos
  gram a ha i j := (D.gram a ha i j).comp_subseq hσ

/-- Compact-window Gram convergence survives a subsequence on the same window. -/
theorem GramOn.subsequence {W : ℝ} (hg : D.GramOn W) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (D.subsequence σ hσ).GramOn W := fun a ha i j => (hg a ha i j).comp_subseq hσ

variable [T3Space M]

/-- Every sequence sampled anywhere in the compact middle slabs has scalar-normalized
cylindrical charts centered at the *sampled physical points* along a subsequence. -/
theorem exists_pointedScalarCharts_on_slab {W b : ℝ} (hb : 0 ≤ b) (hW : b < W)
    (hgram : D.GramOn W) {p : ℕ → M}
    (hp : ∀ᶠ n in atTop, p n ∈ D.chart n '' (univ ×ˢ Icc (-b) b)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (PointedScalarCylinderCharts g (p ∘ σ)) := by
  classical
  let K := (univ : Set S) ×ˢ Icc (-b) b
  let z (n : ℕ) : S × ℝ := if h : p n ∈ D.chart n '' K then h.choose else (D.angle,0)
  have hz (n : ℕ) : z n ∈ K := by
    dsimp [z]
    split_ifs with h
    · exact h.choose_spec.1
    · simp [K, hb]
  have hzval : ∀ᶠ n in atTop, D.chart n (z n) = p n := hp.mono fun n hn => by
    dsimp only [z]
    rw [dite_eq_left hn]
    exact hn.choose_spec.2
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨x,hx,σ,hσ,hlim⟩ := hK.tendsto_subseq hz
  let E := D.subsequence σ hσ
  have hEg : E.GramOn W := hgram.subsequence D hσ
  let w := z ∘ σ
  have hw : Tendsto w atTop (𝓝 x) := hlim
  obtain ⟨q,_,hxq,_,_⟩ := exists_distinct_angular_poles x.1
  let χ := stereographic' 3 q
  let a : E₃ → S := χ.symm
  have ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a := stereographicInverse_isLocalDiffeomorph q
  have hxχ : x.1 ∈ χ.source := by simpa [χ] using hxq
  have h₁ : Tendsto (fun n => (w n).1) atTop (𝓝 x.1) := continuous_fst.continuousAt.tendsto.comp hw
  have hχ : ∀ᶠ n in atTop, (w n).1 ∈ χ.source := h₁.eventually (χ.open_source.mem_nhds hxχ)
  let v := fun n => (χ (w n).1,(w n).2)
  let y : V := (χ x.1,x.2)
  have hv : Tendsto v atTop (𝓝 y) := ((χ.continuousAt hxχ).tendsto.comp h₁).prodMk_nhds
    (continuous_snd.continuousAt.tendsto.comp hw)
  let U := (univ : Set E₃) ×ˢ Ioo (-W) W
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hy : y ∈ U := ⟨mem_univ _,by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have hsc := (Metric.tendstoUniformlyOn_iff.mp
    (E.scaled_scalar_uniform_on_slab (lt_of_le_of_lt hb hW) hW hEg))
    (6 / E.linkScale) (div_pos (by norm_num) E.linkScale_pos)
  have hgood : ∀ᶠ n in atTop, (w n).1 ∈ χ.source ∧
      E.chart n (w n) = p (σ n) ∧ 0 < metricScalarAt g (p (σ n)) := by
    filter_upwards [hχ,hσ.tendsto_atTop.eventually hzval,hsc] with n hA hB hC
    have hb : E.chart n (w n) = p (σ n) := hB
    refine ⟨hA,hb,?_⟩
    have hh := hC (w n) (hz (σ n))
    rw [hb,Real.dist_eq,abs_lt] at hh
    apply (mul_pos_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos (E.scale_pos n)))).mp
    linarith only [hh.2]
  obtain ⟨N,φ,hφ,hφeq,hgram⟩ :=
    E.exists_product_charts_on_window (lt_of_le_of_lt hb hW) hEg a ha
  obtain ⟨A,hA⟩ := eventually_atTop.mp hgood
  let τ := fun n : ℕ => n+A
  let ρ := fun n : ℕ => τ n + N
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_right h A
  have hρ : StrictMono ρ := fun _ _ h => Nat.add_lt_add_right (hτ h) N
  have hh n := hA (ρ n) (show A ≤ ρ n by dsimp [ρ,τ]; omega)
  have he (n : ℕ) : φ (τ n) (v (ρ n)) = p (σ (ρ n)) := by
    have hk := (hz (σ (ρ n))).2
    rw [hφeq (τ n) (v (ρ n)) (by
      change (z _).2 ∈ Ioo (-W) W
      constructor <;> linarith [hk.1,hk.2])]
    change E.chart (ρ n) (χ.symm (χ (w (ρ n)).1),(w (ρ n)).2) = _
    rw [χ.left_inv (hh n).1]
    exact (hh n).2.1
  have hj := pointedScalarCharts_of_product_gram g (fun n => φ (τ n)) (fun n => hφ (τ n))
    (fun n => E.scale (ρ n)) (fun n => E.scale_pos _) a ha E.linkScale_pos hU
    (fun i j => (hgram i j).comp_subseq hτ) (hv.comp hρ.tendsto_atTop) hy
    (fun n => (he n).symm ▸ (hh n).2.2)
  refine ⟨σ ∘ ρ,hσ.comp hρ,?_⟩
  have heq : (fun n => φ (τ n) ((v ∘ ρ) n)) = p ∘ (σ ∘ ρ) := funext he
  rw [← heq]
  exact ⟨hj⟩

/-- Scalar-pointed cylinder charts for the defining compact middle slabs. -/
theorem exists_pointedScalarCharts_on_middle_slabs {p : ℕ → M}
    (hp : ∀ᶠ n in atTop, p n ∈ D.chart n '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (PointedScalarCylinderCharts g (p ∘ σ)) :=
  D.exists_pointedScalarCharts_on_slab (by norm_num) (by norm_num) D.gram hp

end BryantBlueprint.MarkedRoundCylinderConvergence
