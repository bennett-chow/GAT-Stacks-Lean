/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-! # The top spectral line near a positive rank-one limit

Use a fixed orthonormal eigenframe at the limit. Writing the line as the graph
of a vector over its first coordinate avoids choosing the other two eigenlines.
-/

noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Tail := ℝ × ℝ

/-- A rank-one symmetric matrix in a frame whose first axis spans the image. -/
def rankOneDiagonal (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![a, 0, 0]

private def lineVector (u : Tail) : Fin 3 → ℝ := ![1, u.1, u.2]

private def graphEigenvalue (A : Mat) (u : Tail) : ℝ :=
  A 0 0 + A 0 1 * u.1 + A 0 2 * u.2

private def graphEquation (v : Mat × Tail) : Tail :=
  let A := v.1
  let u := v.2
  (A 1 0 + A 1 1*u.1 + A 1 2*u.2 - graphEigenvalue A u*u.1,
   A 2 0 + A 2 1*u.1 + A 2 2*u.2 - graphEigenvalue A u*u.2)

private def entry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem graph_smooth : ContDiff ℝ ω graphEquation := by
  change ContDiff ℝ ω (fun v : Mat × Tail =>
    (entry 1 0 v.1 + entry 1 1 v.1*v.2.1 + entry 1 2 v.1*v.2.2 -
      (entry 0 0 v.1 + entry 0 1 v.1*v.2.1 + entry 0 2 v.1*v.2.2)*v.2.1,
     entry 2 0 v.1 + entry 2 1 v.1*v.2.1 + entry 2 2 v.1*v.2.2 -
      (entry 0 0 v.1 + entry 0 1 v.1*v.2.1 + entry 0 2 v.1*v.2.2)*v.2.2))
  fun_prop

private theorem graph_at_diagonal (a : ℝ) (u : Tail) :
    graphEquation (rankOneDiagonal a, u) = (-a) • u := by
  ext <;> simp [graphEquation, graphEigenvalue, rankOneDiagonal, diagonal, of_apply]

private theorem graph_invertible {a : ℝ} (ha : 0 < a) :
    (fderiv ℝ graphEquation (rankOneDiagonal a, (0 : Tail)) ∘L
      ContinuousLinearMap.inr ℝ Mat Tail).IsInvertible := by
  let L := (-a) • ContinuousLinearMap.id ℝ Tail
  have hL : HasFDerivAt (fun u : Tail => (-a) • u) L 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Tail)).const_smul (-a)
  have hpartial := (graph_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp
    (0 : Tail) (hasFDerivAt_prodMk_right (E := Mat) (𝕜 := ℝ) (rankOneDiagonal a) (0 : Tail))
  have hsame : (fun u : Tail => graphEquation (rankOneDiagonal a, u)) = fun u => (-a) • u :=
    funext (graph_at_diagonal a)
  change HasFDerivAt (fun u : Tail => graphEquation (rankOneDiagonal a, u)) _ 0 at hpartial
  rw [hsame] at hpartial
  have hEq : (fderiv ℝ graphEquation (rankOneDiagonal a, (0 : Tail)) ∘L
      ContinuousLinearMap.inr ℝ Mat Tail) = L := hpartial.unique hL
  rw [hEq]
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (-a)⁻¹ • ContinuousLinearMap.id ℝ Tail)
  all_goals
    apply ContinuousLinearMap.ext
    intro u
    simp [L, smul_smul, ha.ne']

private theorem exists_line_graph {a : ℝ} (ha : 0 < a) :
    ∃ v : Mat → Tail, v (rankOneDiagonal a) = 0 ∧ ContDiffAt ℝ ω v (rankOneDiagonal a) ∧
      ∀ᶠ A in 𝓝 (rankOneDiagonal a), graphEquation (A, v A) = 0 := by
  let point := (rankOneDiagonal a, (0 : Tail))
  have hc : ContDiffAt ℝ ω graphEquation point := graph_smooth.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn (graph_invertible ha),
    hc.implicitFunction_apply_self hn _, hc.contDiffAt_implicitFunction hn _, ?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn (graph_invertible ha)] with A hA
  exact hA.trans (by simp only [point, graph_at_diagonal, smul_zero])

/-- The line is an eigenspace, and every nonzero real eigenvector at or above
its eigenvalue spans the same line. -/
structure IsSimpleTopLine (A : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) (v : Fin 3 → ℝ) : Prop where
  nonzero : v ≠ 0
  eigen : A *ᵥ v = lam • v
  maximal_simple : ∀ μ : ℝ, lam ≤ μ → ∀ y : Fin 3 → ℝ, y ≠ 0 → A *ᵥ y = μ • y →
    μ = lam ∧ ∃ c : ℝ, y = c • v

private def tailBlock (A : Mat) (u : Tail) (i j : Fin 2) : ℝ :=
  A i.succ j.succ - lineVector u i.succ * A 0 j.succ

private theorem eigen_of_graph_eq {A : Mat} {u : Tail} (h : graphEquation (A, u) = 0) :
    A *ᵥ lineVector u = graphEigenvalue A u • lineVector u := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [graphEquation, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lineVector,
    graphEigenvalue] at * <;> linarith

private theorem top_of_graph {A : Mat} {u : Tail} (hg : graphEquation (A, u) = 0)
    (hb : ∀ i, |tailBlock A u i 0| + |tailBlock A u i 1| < graphEigenvalue A u) :
    IsSimpleTopLine A (graphEigenvalue A u) (lineVector u) := by
  have hv := eigen_of_graph_eq hg
  refine ⟨fun h => one_ne_zero (congrFun h 0), hv, ?_⟩
  intro μ hμ y hy he
  let z := fun i : Fin 2 => y i.succ - y 0 * lineVector u i.succ
  have hz (i : Fin 2) : μ*z i = tailBlock A u i 0*z 0 + tailBlock A u i 1*z 1 := by
    have e₀ := congrFun he 0
    have eᵢ := congrFun he i.succ
    have vᵢ := congrFun hv i.succ
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, graphEigenvalue, lineVector] at e₀ eᵢ vᵢ
    dsimp [z, tailBlock]
    fin_cases i <;> simp [lineVector] at *
    · linear_combination -eᵢ + e₀ * u.1 + vᵢ * y 0
    · linear_combination -eᵢ + e₀ * u.2 + vᵢ * y 0
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 2 => |z i|)
    Finset.univ_nonempty
  have hzero : z j = 0 := by
    by_contra hn
    have hjpos := abs_pos.mpr hn
    have hpos : 0 ≤ μ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((hb j).le.trans hμ)
    have hle : μ * |z j| ≤ (|tailBlock A u j 0| + |tailBlock A u j 1|) * |z j| := by
      calc
        _ = |μ*z j| := by rw [abs_mul, abs_of_nonneg hpos]
        _ ≤ _ := by
          rw [hz j, add_mul]
          apply (abs_add_le _ _).trans
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hj 0 (Finset.mem_univ _)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hj 1 (Finset.mem_univ _)) (abs_nonneg _))
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right ((hb j).trans_le hμ) hjpos)
  have heq (i : Fin 2) : z i = 0 := by
    apply abs_nonpos_iff.mp
    simpa only [hzero, abs_zero] using hj i (Finset.mem_univ _)
  have hvec : y = y 0 • lineVector u := by
    ext i
    refine Fin.cases (by simp [lineVector]) (fun j => ?_) i
    exact sub_eq_zero.mp (heq j)
  have hfirst : y 0 ≠ 0 := fun h => hy (by simpa [h] using hvec)
  have h₀ := congrFun he 0
  rw [hvec, Matrix.mulVec_smul, hv] at h₀
  change y 0 * (graphEigenvalue A u * 1) = μ * (y 0 * 1) at h₀
  exact ⟨by rcases mul_eq_zero.mp (show (μ - graphEigenvalue A u)*y 0 = 0 by linarith) with h|h
            · linarith
            · contradiction, y 0, hvec⟩


/-- Matrix of the orthogonal projector onto a single Euclidean line. -/
def lineProjectionMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v i * v j / (∑ k, v k ^ 2)

theorem lineProjectionMatrix_starProjection (v : Fin 3 → ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (lineProjectionMatrix v *ᵥ ⇑w) =
      (ℝ ∙ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))).starProjection w := by
  rw [Submodule.starProjection_singleton, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  ext i
  simp [lineProjectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    div_eq_mul_inv]
  ring

private theorem lineProjection_smul {v : Fin 3 → ℝ} {c : ℝ} (hc : c ≠ 0) :
    lineProjectionMatrix (c • v) = lineProjectionMatrix v := by
  ext i j
  simp only [lineProjectionMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  field_simp

/-- Reversing the orientation changes the Hodge-dual representative by a sign. -/
theorem lineProjectionMatrix_neg (v : Fin 3 → ℝ) :
    lineProjectionMatrix (-v) = lineProjectionMatrix v := by
  simpa using lineProjection_smul (v := v) (c := -1) (by norm_num)

/-- Defined at a simple real top eigenspace. Values on the complement are
an extension used only to express local derivatives in the ambient matrix space. -/
def topLineProjection (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  open Classical in
  if h : ∃ l v, IsSimpleTopLine A l v then lineProjectionMatrix h.choose_spec.choose else 0

theorem IsSimpleTopLine.projection_eq {A : Mat} {l : ℝ} {v : Fin 3 → ℝ}
    (h : IsSimpleTopLine A l v) : topLineProjection A = lineProjectionMatrix v := by
  classical
  have h₀ : ∃ l v, IsSimpleTopLine A l v := ⟨l, v, h⟩
  rw [topLineProjection, dite_eq_left h₀]
  let w := h₀.choose_spec.choose
  have hw : IsSimpleTopLine A h₀.choose w := h₀.choose_spec.choose_spec
  by_cases he : l ≤ h₀.choose
  · obtain ⟨-, c, heq⟩ := h.maximal_simple _ he w hw.nonzero hw.eigen
    have hc : c ≠ 0 := fun h => hw.nonzero (by simpa [h] using heq)
    change lineProjectionMatrix w = _
    rw [heq, lineProjection_smul hc]
  · obtain ⟨-, c, heq⟩ := hw.maximal_simple _ (le_of_not_ge he) v h.nonzero h.eigen
    have hc : c ≠ 0 := fun hc => h.nonzero (by simpa [hc] using heq)
    rw [heq, lineProjection_smul hc]

private theorem eventual_top {a : ℝ} (ha : 0 < a) {u : Mat → Tail}
    (hu : ContinuousAt u (rankOneDiagonal a))
    (hg : ∀ᶠ A in 𝓝 (rankOneDiagonal a), graphEquation (A, u A) = 0) :
    ∀ᶠ A in 𝓝 (rankOneDiagonal a),
      IsSimpleTopLine A (graphEigenvalue A (u A)) (lineVector (u A)) := by
  have hvalue : ContinuousAt (fun A => graphEigenvalue A (u A)) (rankOneDiagonal a) := by
    change ContinuousAt (fun A => entry 0 0 A + entry 0 1 A*(u A).1 + entry 0 2 A*(u A).2) _
    fun_prop
  have htail (i j : Fin 2) : ContinuousAt (fun A => tailBlock A (u A) i j) (rankOneDiagonal a) := by
    have hcoord : ContinuousAt (fun A => lineVector (u A) i.succ) (rankOneDiagonal a) := by
      fin_cases i
      · exact hu.fst
      · exact hu.snd
    exact (entry i.succ j.succ).continuous.continuousAt.sub
      (hcoord.mul (entry 0 j.succ).continuous.continuousAt)
  have hsmall : ∀ i : Fin 2, ∀ᶠ A in 𝓝 (rankOneDiagonal a),
      |tailBlock A (u A) i 0| + |tailBlock A (u A) i 1| < graphEigenvalue A (u A) := by
    intro i
    apply ((htail i 0).abs.add (htail i 1).abs).eventually_lt hvalue
    fin_cases i <;> simpa [tailBlock, rankOneDiagonal, lineVector, diagonal,
      graphEigenvalue] using ha
  filter_upwards [hg, (Filter.eventually_all.mpr hsmall)] with A hA hb
  exact top_of_graph hA hb

private def ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem contDiff_line_graph_projection :
    ContDiff ℝ ω (fun u : Tail => lineProjectionMatrix (lineVector u)) := by
  apply ofCoefficients.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have coord (k : Fin 3) : ContDiff ℝ ω (fun u : Tail => lineVector u k) := by
    fin_cases k
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
  change ContDiff ℝ ω (fun u : Tail => lineVector u i * lineVector u j /
    (∑ k, lineVector u k^2))
  apply ((coord i).mul (coord j)).div
  · fun_prop (disch := exact coord _)
  · intro u
    simp only [lineVector, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, one_pow]
    positivity

/-- Smooth selection at every positive rank-one sectional matrix in an adapted
orthonormal frame. The two lower eigenvalues may coincide or cross. -/
private theorem analytic_topLineProjection_rankOne {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ ω topLineProjection (rankOneDiagonal a) ∧
      ∀ᶠ A in 𝓝 (rankOneDiagonal a), ∃ l v, IsSimpleTopLine A l v := by
  obtain ⟨u, _, hu, hg⟩ := exists_line_graph ha
  have ht := eventual_top ha hu.continuousAt hg
  constructor
  · apply (contDiff_line_graph_projection.contDiffAt.comp _ hu).congr_of_eventuallyEq
    exact ht.mono fun A h => h.projection_eq
  · exact ht.mono fun _ h => ⟨_, _, h⟩

/-- Open set of matrices with a locally analytic, simple top-line projection. -/
def simpleTopProjectionDomain : Set Mat :=
  interior {A | ContDiffAt ℝ ω topLineProjection A ∧ ∃ l v, IsSimpleTopLine A l v}

theorem rankOneDiagonal_mem_simpleTopProjectionDomain {a : ℝ} (ha : 0 < a) :
    rankOneDiagonal a ∈ simpleTopProjectionDomain := by
  obtain ⟨hs, he⟩ := analytic_topLineProjection_rankOne ha
  exact mem_interior_iff_mem_nhds.mpr ((hs.eventually (by simp)).and he)

theorem topLineProjection_contDiffAt_rankOne {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ ∞ topLineProjection (rankOneDiagonal a) ∧
      ∀ᶠ A in 𝓝 (rankOneDiagonal a), ∃ l v, IsSimpleTopLine A l v := by
  obtain ⟨hs, he⟩ := analytic_topLineProjection_rankOne ha
  exact ⟨hs.of_le (by simp), he⟩

set_option backward.isDefEq.respectTransparency false in
/-- Chain rule for the actual top-line projector at a moving sequence.
This also applies when the lower two eigenvalues meet. -/
theorem topLineProjection_derivative_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) {A : ℕ → E → Mat} {x : ℕ → E}
    (hA : Tendsto (fun i => A i (x i)) atTop (𝓝 (rankOneDiagonal a)))
    (hd : ∀ i, DifferentiableAt ℝ (A i) (x i))
    (hjet : Tendsto (fun i => fderiv ℝ (A i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (fun y => topLineProjection (A i y)) (x i)) atTop (𝓝 0) := by
  have hs := (topLineProjection_contDiffAt_rankOne ha).1
  have hc := (hs.continuousAt_fderiv (by simp)).tendsto.comp hA
  have hnear := hA.eventually ((hs.of_le (m := 1) (by simp)).eventually (by simp))
  have hprod := hc.prodMk_nhds hjet
  have hc₂ : ContinuousAt
      (fun p : (Mat →L[ℝ] Mat) × (E →L[ℝ] Mat) => p.1.comp p.2)
      (fderiv ℝ topLineProjection (rankOneDiagonal a), 0) :=
    continuousAt_fst.clm_comp continuousAt_snd
  have hcomp := hc₂.tendsto.comp hprod
  apply (show Tendsto (fun i => (fderiv ℝ topLineProjection (A i (x i))).comp
      (fderiv ℝ (A i) (x i))) atTop (𝓝 0) by simpa [Function.comp_def] using hcomp).congr'
  filter_upwards [hnear] with i hi
  exact (fderiv_comp (x i) (hi.differentiableAt (by simp)) (hd i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The same finite-dimensional derivative applied to a vanishing input jet.
The tangent vector can be a covariant component in a different frame for each i. -/
theorem topLineProjection_applied_jet_tendsto_zero {a : ℝ} (ha : 0 < a)
    {B D : ℕ → Mat} (hB : Tendsto B atTop (𝓝 (rankOneDiagonal a)))
    (hD : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ topLineProjection (B i) (D i)) atTop (𝓝 0) := by
  have hc := ((topLineProjection_contDiffAt_rankOne ha).1.continuousAt_fderiv
    (by simp)).tendsto.comp hB
  have hc₂ : ContinuousAt (fun p : (Mat →L[ℝ] Mat) × Mat => p.1 p.2)
      (fderiv ℝ topLineProjection (rankOneDiagonal a), 0) :=
    continuousAt_fst.clm_apply continuousAt_snd
  simpa [Function.comp_def] using hc₂.tendsto.comp (hc.prodMk_nhds hD)

end RicciFlow.VolumeDichotomy
