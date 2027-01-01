/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestL2
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeakDirichlet

/-! # The weak Dirichlet correction as a pair of square-integrable fields

The zero-boundary Sobolev space is realized as the closure of the graph of the
covariant derivative on compactly supported smooth test sections. Both entries
are actual `L²` classes expressed in a common measurable orthonormal frame.
The weighted Poincaré inequality gives uniqueness of the weak solution.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) {Ω : Set M}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem valueL2_sub (U V : dirichletTestFields Ω) :
    F.valueL2 f (U - V) = F.valueL2 f U - F.valueL2 f V := by
  apply Lp.ext
  have hv (W : dirichletTestFields Ω) : ⇑(F.valueL2 f W) =ᵐ[μ]
      fun x => Real.exp (f x / 2) • F.coords x (W.val x) :=
    (F.weightedCoords_memLp f W.val (dirichletTestFields_hasCompactSupport W)).coeFn_toLp
  filter_upwards [hv (U-V), hv U, hv V, Lp.coeFn_sub (F.valueL2 f U) (F.valueL2 f V)]
    with x hsub hU hV hdiff
  rw [hsub, hdiff, Pi.sub_apply, hU, hV, ← smul_sub]
  congr 1
  ext i
  change g.inner x (F.vec i x) (U.val x - V.val x) = _
  exact map_sub _ _ _

theorem norm_derivL2_sub_sq (U V : dirichletTestFields Ω) :
    ‖F.derivL2 f U - F.derivL2 f V‖ ^ 2 = vectorDirichletForm g f Ω (U-V) (U-V) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    F.inner_derivL2, F.inner_derivL2, F.inner_derivL2]
  have hsym : vectorDirichletForm g f Ω U V = vectorDirichletForm g f Ω V U := by
    rw [← F.inner_derivL2, ← F.inner_derivL2, real_inner_comm]
  simp only [map_sub, LinearMap.sub_apply, hsym]
  ring

theorem norm_valueL2_sub_sq_le (h : PositiveSolitonChart g f)
    (U V : dirichletTestFields Ω) :
    ‖F.valueL2 f U - F.valueL2 f V‖ ^ 2 ≤ 4 * vectorDirichletForm g f Ω (U-V) (U-V) := by
  rw [← valueL2_sub, ← real_inner_self_eq_norm_sq, F.inner_valueL2]
  exact h.weighted_vector_poincare _ (dirichletTestFields_hasCompactSupport (U - V))

/-- The zero-boundary weighted first Sobolev space as the closure of the test-field graph. -/
def MeasurableTangentFrame.dirichletGraph (f : C^∞⟮I₄, M; ℝ⟯) (Ω : Set M) :
    Set (Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ) :=
  closure (range (fun W : dirichletTestFields Ω => (F.valueL2 f W, F.derivL2 f W)))

/-- Existence and uniqueness of a zero-boundary weak solution of `Δ_{-f}V = Q`.
The resulting pair consists of the weighted value and its weighted weak covariant derivative. -/
theorem PositiveSolitonChart.existsUnique_dirichlet_solution_on (h : PositiveSolitonChart g f)
    (Q : Vec) (Ω : Set M) (hloc : ∃ P : Vec, HasCompactSupport P ∧ ∀ x ∈ Ω, P x = Q x) :
    ∃! Z ∈ F.dirichletGraph f Ω, ∀ W : dirichletTestFields Ω,
        inner ℝ Z.2 (F.derivL2 f W) =
          -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
  let b := vectorDirichletForm g f Ω
  let graph := fun W : dirichletTestFields Ω => (F.valueL2 f W, F.derivL2 f W)
  obtain ⟨U, hU, hweak⟩ := h.exists_weak_vector_dirichlet_on Q Ω hloc
  have hlim₁ : CauchySeq (fun n => F.valueL2 f (U n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hU (ε^2/4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm_sub]
    nlinarith only [hN m hm n hn, norm_valueL2_sub_sq_le F h (U m) (U n),
      norm_nonneg (F.valueL2 f (U m) - F.valueL2 f (U n)), hε]
  have hlim₂ : CauchySeq (fun n => F.derivL2 f (U n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hU (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm_sub]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((norm_derivL2_sub_sq F (U m) (U n)).trans_lt (hN m hm n hn))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hlim₁
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hlim₂
  have hgraph : (v, d) ∈ closure (range graph) :=
    mem_closure_of_tendsto (hv.prodMk_nhds hd) (.of_forall fun n => mem_range_self (U n))
  have hsol (W : dirichletTestFields Ω) : inner ℝ d (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
    apply tendsto_nhds_unique (hd.inner tendsto_const_nhds)
    simpa only [F.inner_derivL2] using hweak W
  refine ⟨(v, d), ⟨hgraph, hsol⟩, ?_⟩
  rintro ⟨v', d'⟩ ⟨hg', hsol'⟩
  have hzero (W : dirichletTestFields Ω) : inner ℝ (d' - d) (F.derivL2 f W) = 0 := by
    rw [inner_sub_left, hsol', hsol, sub_self]
  have hzall (Z : _ × _) (hZ : Z ∈ closure (range graph)) : inner ℝ (d' - d) Z.2 = 0 := by
    apply closure_minimal (t := {p : _ × _ | inner ℝ (d' - d) p.2 = 0}) _ _ hZ
    · rintro _ ⟨W, rfl⟩
      exact hzero W
    · exact isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have heqd : d' = d := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_right, hzall (v', d') hg', hzall (v, d) hgraph, sub_self]
  apply Prod.ext _ heqd
  obtain ⟨P, hP, hlim⟩ := mem_closure_iff_seq_limit.mp hg'
  choose W hW using hP
  have hPW : (fun n => graph (W n)) = P := funext hW
  have hP' : Tendsto (fun n => graph (W n)) atTop (𝓝 (v', d')) := hPW.symm ▸ hlim
  have hV' : Tendsto (fun n => F.valueL2 f (W n)) atTop (𝓝 v') :=
    (continuous_fst.tendsto (v', d')).comp hP'
  have hD' : Tendsto (fun n => F.derivL2 f (W n)) atTop (𝓝 d') :=
    (continuous_snd.tendsto (v', d')).comp hP'
  have hproj : ‖v' - v‖ ^ 2 ≤ 4 * ‖d' - d‖ ^ 2 := le_of_tendsto_of_tendsto'
    ((hV'.sub hv).norm.pow 2)
    (((hD'.sub hd).norm.pow 2).const_mul 4)
    (fun n => (norm_valueL2_sub_sq_le F h (W n) (U n)).trans_eq
      (congrArg (4 * ·) (norm_derivL2_sub_sq F (W n) (U n)).symm))
  rw [heqd, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hproj
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v' - v)]))

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.existsUnique_dirichlet_solution_on (h : NormalizedSmoothSoliton g f)
    (Q : Vec) (Ω : Set M) (hloc : ∃ P : Vec, HasCompactSupport P ∧ ∀ x ∈ Ω, P x = Q x) :
    ∃! Z ∈ F.dirichletGraph f Ω, ∀ W : dirichletTestFields Ω,
        inner ℝ Z.2 (F.derivL2 f W) =
          -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ :=
  h.toChart.existsUnique_dirichlet_solution_on F Q Ω hloc

/-- Unrestricted smooth forcing on a soliton potential sublevel. -/
theorem NormalizedSmoothSoliton.existsUnique_dirichlet_solution (h : NormalizedSmoothSoliton g f)
    (Q : Vec) (t : ℝ) :
    ∃! Z ∈ F.dirichletGraph f {x : M | f x < t},
      ∀ W : dirichletTestFields {x : M | f x < t}, inner ℝ Z.2 (F.derivL2 f W) =
        -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
  obtain ⟨P, hp, hpq⟩ := h.exists_compact_forcing Q t
  exact h.existsUnique_dirichlet_solution_on F Q _ ⟨P, hp, fun x hx => hpq x hx.le⟩

end BryantBlueprint
