/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeLink
import RicciFlow.Bamler.Structure.FactorTenLinkPolygonLimit

/-! # Completeness of the limit fibers in Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (lines ~7326–7340), and
the project notes, "Small annuli on the selected fibers"
and "Testing a link circle with finitely many chords".

The frozen `TwoSplitConeLinkCompletenessStatement` is reduced here to two children.

1. *Fiber points* (`TwoSplitConeFiberPointsStatement`): along a subsequence on which the
   selected levels `(a, b)` converge to `(α, β)`, every point `p` of the slice `u = (α, β)`
   of the cone product with `r > 0` is the limit of chart preimages of points on the exact
   selected fibers (implicit function theorem, or Brouwer's theorem in the transverse
   disk, from the convergence of the splitting coordinates).
2. *Chords* (`TwoSplitConeFloorChordsStatement`): a uniform curvature-radius floor at
   points converging to the ray `r ∈ (0, 1]` of that slice, together with the entropy
   noncollapsing of the rows, gives nearly Euclidean normal charts at a fixed physical
   scale; at cone radii `r ≪ ρ` the rescaled chart images of `2m` equally spaced points on
   the link circle have one-step and two-step chord lengths tending to `2 sin (h / 2)` and
   `2 sin h`, `h = ℓ / (2m)`.

Proved here: the subsequence of levels, the potential cutoff `F` on the ray, the
transfer of the floor to the fiber points, and the final contradiction with
`false_of_tendsto_cyclic_chords` when `ℓ < 2π`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## Children -/

/-- **Child (fiber points near the slice).** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332): "by the implicit function
theorem" points of the selected fibers `\vec y_i(\cdot, t'_i)^{-1}(\vec a_i)` approach every
regular point of the slice `\vec y_\infty = \vec a_\infty`; see
the project notes, "Small annuli on the selected fibers".
Here: if along the subsequence `φ` the levels converge to `(α, β)`, then every cone point
`p` with `r > 0` and `u = (α, β)` is a limit of chart points `q i` whose images lie on
the exact selected fibers. (The splitting coordinates are smooth and converge uniformly
on compact sets to `u` in the charts, so a degree argument in the transverse disk
`{θ} × {r} × D((α, β), ε)` gives the points.) -/
def TwoSplitConeFiberPointsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (a b : ℕ → ℝ) (α β : ℝ),
  Tendsto (fun i => a (C.subsequence (φ i))) atTop (𝓝 α) →
  Tendsto (fun i => b (C.subsequence (φ i))) atTop (𝓝 β) →
  ∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.2 = (α, β) →
  ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
    y (C.subsequence (φ i)) 0 (t (C.subsequence (φ i))) (C.chart (φ i) (q i)) =
        a (C.subsequence (φ i)) ∧
      y (C.subsequence (φ i)) 1 (t (C.subsequence (φ i))) (C.chart (φ i) (q i)) =
        b (C.subsequence (φ i))

/-- **Child (chord test from the curvature floor).** Bamler III, proof of
`Prop_eps_reg_codim_4_weaker` (`RF-30-arxiv-2.tex` ~7332–7340) and
the project notes, "Small annuli on the selected fibers"
and "Testing a link circle with finitely many chords". Suppose the curvature radius is at
least `ρ > 0` at chart points converging to each point of the ray `0 < r ≤ 1`,
`u = (α, β)`. These points have bounded potential, so the entropy bound of the rows gives
volume noncollapsing at a fixed scale `s < ρ`, and the normal-chart theorem
(`RicciFlow.Geometry.Comparison.exists_normal_chart_of_unit_curvature_volume`) gives
nearly Euclidean charts of a fixed radius. At cone radii `r_j ↓ 0` the whole link circle
at radius `r_j` lies in such a chart; dividing the normal coordinates by `r_j` and using
the buffered distance comparison on wedges of angle `2h`, the images of `2m` equally
spaced circle points (angular step `h = ℓ / (2m)`, `m` large) have one-step and two-step
chord lengths tending to `2 sin (h / 2)` and `2 sin h`. Periodicity of the charts gives
`2m`-periodic configurations. For `ℓ < 2π` the conclusion contradicts
`false_of_tendsto_cyclic_chords`, so there the statement holds only because its floor
hypothesis is unsatisfiable: this child carries the whole step "floor ⇒ smooth vertex ⇒
`ℓ = 2π`" of the completeness argument. -/
def TwoSplitConeFloorChordsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (-2 : ℝ) (-1)) →
  ∀ C : TwoSplitConeLinkCharts X y t,
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (α β ρ : ℝ), 0 < ρ →
  (∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = (α, β) →
    ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
        (C.chart (φ i) (q i)) (t (C.subsequence (φ i)))) →
  ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℕ → EuclideanSpace ℝ (Fin 4),
    (∀ i j, P i (j + 2 * m) = P i j) ∧
    (∀ j, Tendsto (fun i => ‖P i (j + 1) - P i j‖) atTop
      (𝓝 (2 * Real.sin (C.length / (2 * m) / 2)))) ∧
    (∀ j, Tendsto (fun i => ‖P i (j + 2) - P i j‖) atTop
      (𝓝 (2 * Real.sin (C.length / (2 * m)))))

/-! ## Assembly -/

/-- **Completeness of the limit fibers over its two children.** -/
theorem twoSplitConeLinkCompleteness_of_children
    (hPts : TwoSplitConeFiberPointsStatement.{u} E)
    (hChords : TwoSplitConeFloorChordsStatement.{u} E) :
    TwoSplitConeLinkCompletenessStatement.{u} E := by
  intro hdim A X δ y hrows t ht C a b hab hfloor
  by_contra hlt
  rw [not_le] at hlt
  -- the levels subconverge
  set S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hSdef
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_Icc
  have hSb : Bornology.IsBounded S := (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨⟨α, β⟩, hαβ, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hSb
    (x := fun n => (a (C.subsequence n), b (C.subsequence n)))
    (fun n => ⟨(hab _).1, (hab _).2⟩)
  rw [hSc.closure_eq] at hαβ
  obtain ⟨⟨hα1, hα2⟩, ⟨hβ1, hβ2⟩⟩ := hαβ
  have hα : Tendsto (fun i => a (C.subsequence (φ i))) atTop (𝓝 α) :=
    (continuous_fst.tendsto _).comp hlim
  have hβ : Tendsto (fun i => b (C.subsequence (φ i))) atTop (𝓝 β) :=
    (continuous_snd.tendsto _).comp hlim
  have hτ := C.age_pos
  -- the potential cutoff on the ray
  set F : ℝ := C.entropy + 1 / C.age + 1 with hFdef
  obtain ⟨ρ, hρ, hfl⟩ := hfloor F
  have hj : Tendsto (fun i => C.subsequence (φ i)) atTop atTop :=
    C.strictMono.tendsto_atTop.comp hφ.tendsto_atTop
  have hray : ∀ p : TwoSplitConeModel, 0 < p.2.1 → p.2.1 ≤ 1 → p.2.2 = (α, β) →
      ∃ q : ℕ → TwoSplitConeModel, Tendsto q atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
        ENNReal.ofReal ρ ≤ curvatureRadius (X (C.subsequence (φ i))).data.S
          (C.chart (φ i) (q i)) (t (C.subsequence (φ i))) := by
    intro p hr hr1 hu
    obtain ⟨q, hq, hev⟩ := hPts hdim A X δ y hrows t ht C φ hφ a b α β hα hβ p hr hu
    refine ⟨q, hq, ?_⟩
    set K : Set TwoSplitConeModel := Metric.closedBall p (p.2.1 / 2) with hKdef
    have hK : IsCompact K := isCompact_closedBall p _
    have hKsub : K ⊆ {p' | 0 < p'.2.1} := by
      intro p' hp'
      have hd : dist p' p ≤ p.2.1 / 2 := hp'
      have h1 : dist p'.2.1 p.2.1 ≤ dist p' p := by
        rw [Prod.dist_eq (x := p') (y := p)]
        refine le_trans ?_ (le_max_right _ _)
        rw [Prod.dist_eq (x := p'.2) (y := p.2)]
        exact le_max_left _ _
      rw [Real.dist_eq] at h1
      change 0 < p'.2.1
      have := (abs_le.mp (h1.trans hd)).1
      linarith
    have hpot := C.potential_converges K hK hKsub (1 / 2) (by norm_num)
    have hpot' := hφ.tendsto_atTop.eventually hpot
    have hqK : ∀ᶠ i in atTop, q i ∈ K := hq.eventually
      (Metric.closedBall_mem_nhds p (by positivity))
    have hcont : Continuous (twoSplitConePotential C.entropy C.age) := by
      unfold twoSplitConePotential
      fun_prop
    have hmod : ∀ᶠ i in atTop, twoSplitConePotential C.entropy C.age (q i) <
        twoSplitConePotential C.entropy C.age p + 1 / 2 :=
      ((hcont.tendsto p).comp hq).eventually (gt_mem_nhds (by linarith))
    have hpF : twoSplitConePotential C.entropy C.age p + 1 / 2 + 1 / 2 ≤ F := by
      have hp1 : p.2.2.1 = α := by rw [hu]
      have hp2 : p.2.2.2 = β := by rw [hu]
      have hnum : p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 4 := by
        rw [hp1, hp2]
        nlinarith
      have : (p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2) / (4 * C.age) ≤ 1 / C.age := by
        rw [div_le_div_iff₀ (by positivity) hτ]
        nlinarith
      simp only [twoSplitConePotential, hFdef]
      linarith
    filter_upwards [hj.eventually hfl, hev, hpot', hqK, hmod] with i hfi hevi hpi hqi hmi
    refine hfi _ hevi.1 hevi.2 ?_
    have := (abs_le.mp (hpi (q i) hqi)).2
    linarith
  obtain ⟨m, hm, P, hper, hone, htwo⟩ :=
    hChords hdim A X δ y hrows t ht C φ hφ α β ρ hρ hray
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ := C.length_pos
  refine false_of_tendsto_cyclic_chords m hm (h := C.length / (2 * m)) (by positivity) ?_
    P hper hone htwo
  rw [show (m : ℝ) * (C.length / (2 * m)) = C.length / 2 by field_simp]
  linarith

end RicciFlow.Bamler.Structure
