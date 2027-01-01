import IndexTheory.Index.ThirdJetScalarMultiplier
import IndexTheory.Index.FourthMatrixProduct

/-! Fixed compact smooth scalar multiplication preserves actual fourth-jet
L2 convergence, using all sixteen jets of one family in their original order.
No reciprocal weak-jet identity or higher Sobolev realization is asserted. -/
noncomputable section
namespace IndexTheory.Index.FourthJetScalarMultiplier
open MeasureTheory Filter Set FirstJetScalarMultiplier SecondJetScalarMultiplier
open ThirdJetScalarMultiplier (thirdProduct third_smul_rule memLp_top_third_multiplier
  tendsto_thirdJet_smul_eLpNorm)
open FourthMatrixProduct (directional orderedJets)
open scoped ENNReal Topology ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The eight jets omitting the innermost direction, in w,t,z order. -/
abbrev withoutFirst (U : Fin 16 → E → V) : Fin 8 → E → V :=
  ![U 0, U 2, U 3, U 8, U 6, U 10, U 11, U 14]

/-- The eight jets containing the innermost direction, in inherited order. -/
abbrev withFirst (U : Fin 16 → E → V) : Fin 8 → E → V :=
  ![U 1, U 4, U 5, U 9, U 7, U 12, U 13, U 15]

/-- Sixteen product terms grouped by the first product rule. -/
def fourthProduct (r : E → ℝ) (v w t z : E) (U : Fin 16 → E → V) : E → V :=
  thirdProduct (directional v r) w t z (withoutFirst U) +
    thirdProduct r w t z (withFirst U)

/-- The literal sixteen terms, with inherited coefficient and input order. -/
theorem fourthProduct_apply (r : E → ℝ) (v w t z : E) (U : Fin 16 → E → V) (x : E) :
    fourthProduct r v w t z U x =
      ((directional z (directional t (directional w (directional v (r))))) x • U 0 x +
        (directional t (directional w (directional v (r)))) x • U 8 x +
        (directional z (directional w (directional v (r)))) x • U 3 x +
        (directional w (directional v (r))) x • U 11 x +
        (directional z (directional t (directional v (r)))) x • U 2 x +
        (directional t (directional v (r))) x • U 10 x +
        (directional z (directional v (r))) x • U 6 x +
        (directional v (r)) x • U 14 x) +
      ((directional z (directional t (directional w (r)))) x • U 1 x +
        (directional t (directional w (r))) x • U 9 x +
        (directional z (directional w (r))) x • U 5 x +
        (directional w (r)) x • U 13 x +
        (directional z (directional t (r))) x • U 4 x +
        (directional t (r)) x • U 12 x +
        (directional z (r)) x • U 7 x +
        (r) x • U 15 x) := rfl

private theorem dir_smooth {u : E → V} (hu : ContDiff ℝ ∞ u) (v : E) :
    ContDiff ℝ ∞ (directional v u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dir_add {u h : E → V} (hu : ContDiff ℝ ∞ u)
    (hh : ContDiff ℝ ∞ h) (v : E) :
    directional v (fun x => u x + h x) =
      fun x => directional v u x + directional v h x := by
  funext x
  exact congrArg (fun T : E →L[ℝ] V => T v)
    (fderiv_fun_add (hu.differentiable (by simp) x) (hh.differentiable (by simp) x))

private theorem third_add {u h : E → V} (hu : ContDiff ℝ ∞ u)
    (hh : ContDiff ℝ ∞ h) (v w t : E) :
    directional t (directional w (directional v (fun x => u x + h x))) =
      fun x => directional t (directional w (directional v u)) x +
        directional t (directional w (directional v h)) x := by
  rw [dir_add hu hh v, dir_add (dir_smooth hu v) (dir_smooth hh v) w,
    dir_add (dir_smooth (dir_smooth hu v) w) (dir_smooth (dir_smooth hh v) w) t]

/-- Exact fourth scalar product rule, without permuting any rough or smooth
input derivative; the Fin16 order is the frozen fourth-matrix order. -/
theorem fourth_smul_rule {r : E → ℝ} {u : E → V}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) (v w t z x : E) :
    directional z (directional t (directional w (directional v (fun y => r y • u y)))) x =
      fourthProduct r v w t z (orderedJets v w t z u) x := by
  have he : directional v (fun y => r y • u y) =
      fun y => directional v r y • u y + r y • directional v u y := by
    funext y
    rw [directional, fderiv_fun_smul (hr.differentiable (by simp) y)
      (hu.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  rw [he, third_add (u := fun y => directional v r y • u y)
    (h := fun y => r y • directional v u y)
    ((dir_smooth hr v).smul hu) (hr.smul (dir_smooth hu v)) w t z]
  change ThirdMatrixProduct.directional z (ThirdMatrixProduct.directional t
      (ThirdMatrixProduct.directional w (fun y => directional v r y • u y))) x +
    ThirdMatrixProduct.directional z (ThirdMatrixProduct.directional t
      (ThirdMatrixProduct.directional w (fun y => r y • directional v u y))) x = _
  rw [third_smul_rule (dir_smooth hr v) hu w t z,
    third_smul_rule hr (dir_smooth hu v) w t z]
  rfl

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The true ordered fourth derivative of a fixed compact smooth scalar is
essentially bounded for the actual measure. -/
theorem memLp_top_fourth_multiplier {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t z : E) :
    MemLp (directional z (directional t (directional w (directional v r)))) ∞ μ :=
  memLp_top_third_multiplier μ (dir_smooth hr v) (hc.fderiv_apply ℝ v) w t z

/-- Every fixed coefficient jet in the exact Fin16 order is essentially bounded. -/
theorem memLp_top_ordered_scalar_jets {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t z : E) :
    ∀ i, MemLp (orderedJets v w t z r i) ∞ μ := by
  intro i
  fin_cases i
  · exact hr.continuous.memLp_top_of_hasCompactSupport hc μ
  · exact memLp_top_directional_multiplier μ hr hc v
  · exact memLp_top_directional_multiplier μ hr hc w
  · exact memLp_top_directional_multiplier μ hr hc t
  · exact memLp_top_second_multiplier μ hr hc v w
  · exact memLp_top_second_multiplier μ hr hc v t
  · exact memLp_top_second_multiplier μ hr hc w t
  · exact memLp_top_third_multiplier μ hr hc v w t
  · exact memLp_top_directional_multiplier μ hr hc z
  · exact memLp_top_second_multiplier μ hr hc v z
  · exact memLp_top_second_multiplier μ hr hc w z
  · exact memLp_top_second_multiplier μ hr hc t z
  · exact memLp_top_third_multiplier μ hr hc v w z
  · exact memLp_top_third_multiplier μ hr hc v t z
  · exact memLp_top_third_multiplier μ hr hc w t z
  · exact memLp_top_fourth_multiplier μ hr hc v w t z

private theorem memLp_third_expression {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t : E)
    {U : Fin 8 → E → V} (hU : ∀ i, MemLp (U i) 2 μ) :
    MemLp (thirdProduct r v w t U) 2 μ := by
  have h0 := (memLp_top_third_multiplier μ hr hc v w t).smul (r := 2) (hU 0)
  have h1 := (memLp_top_second_multiplier μ hr hc v w).smul (r := 2) (hU 3)
  have h2 := (memLp_top_second_multiplier μ hr hc v t).smul (r := 2) (hU 2)
  have h3 := (memLp_top_directional_multiplier μ hr hc v).smul (r := 2) (hU 6)
  have h4 := (memLp_top_second_multiplier μ hr hc w t).smul (r := 2) (hU 1)
  have h5 := (memLp_top_directional_multiplier μ hr hc w).smul (r := 2) (hU 5)
  have h6 := (memLp_top_directional_multiplier μ hr hc t).smul (r := 2) (hU 4)
  have h7 := hr.continuous.memLp_top_of_hasCompactSupport hc μ |>.smul (r := 2) (hU 7)
  exact (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7)

/-- Actual L2 membership of all sixteen fourth-product terms follows from the
fixed coefficient and the actual input L2 memberships. -/
theorem memLp_fourthProduct {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t z : E)
    {U : Fin 16 → E → V} (hU : ∀ i, MemLp (U i) 2 μ) :
    MemLp (fourthProduct r v w t z U) 2 μ := by
  have hA : ∀ i, MemLp (withoutFirst U i) 2 μ := by
    intro i
    fin_cases i <;> exact hU _
  have hB : ∀ i, MemLp (withFirst U i) 2 μ := by
    intro i
    fin_cases i <;> exact hU _
  exact (memLp_third_expression μ (dir_smooth hr v) (hc.fderiv_apply ℝ v) w t z hA).add
    (memLp_third_expression μ hr hc w t z hB)

/-- A fixed smooth compact scalar preserves fourth-jet convergence from all
sixteen ordered L2 limits of ONE original smooth family. -/
theorem tendsto_fourthJet_smul_eLpNorm {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t z : E)
    {U : Fin 16 → E → V} (hU : ∀ i, MemLp (U i) 2 μ)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧
      ∀ i, MemLp (orderedJets v w t z (s n) i) 2 μ)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (orderedJets v w t z (s n) i - U i) 2 μ)
      l (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (directional z (directional t (directional w (directional v (fun x => r x • s n x)))) -
        fourthProduct r v w t z U) 2 μ) l (𝓝 0) := by
  have hdr := dir_smooth hr v
  have hdc := hc.fderiv_apply ℝ v
  have hmA : ∀ i, MemLp (withoutFirst U i) 2 μ := by
    intro i
    fin_cases i <;> exact hU _
  have hmB : ∀ i, MemLp (withFirst U i) 2 μ := by
    intro i
    fin_cases i <;> exact hU _
  have hsA : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧
      ∀ i, MemLp (ThirdMatrixProduct.orderedJets w t z (s n) i) 2 μ := by
    filter_upwards [hs] with n hn
    refine ⟨hn.1, fun i => ?_⟩
    fin_cases i
    · exact hn.2 0
    · exact hn.2 2
    · exact hn.2 3
    · exact hn.2 8
    · exact hn.2 6
    · exact hn.2 10
    · exact hn.2 11
    · exact hn.2 14
  have hsB : ∀ᶠ n in l, ContDiff ℝ ∞ (directional v (s n)) ∧
      ∀ i, MemLp (ThirdMatrixProduct.orderedJets w t z (directional v (s n)) i) 2 μ := by
    filter_upwards [hs] with n hn
    refine ⟨dir_smooth hn.1 v, fun i => ?_⟩
    fin_cases i
    · exact hn.2 1
    · exact hn.2 4
    · exact hn.2 5
    · exact hn.2 9
    · exact hn.2 7
    · exact hn.2 12
    · exact hn.2 13
    · exact hn.2 15
  have hlimA : ∀ i, Tendsto (fun n => eLpNorm
      (ThirdMatrixProduct.orderedJets w t z (s n) i - withoutFirst U i) 2 μ) l (𝓝 0) := by
    intro i
    fin_cases i
    · exact hlim 0
    · exact hlim 2
    · exact hlim 3
    · exact hlim 8
    · exact hlim 6
    · exact hlim 10
    · exact hlim 11
    · exact hlim 14
  have hlimB : ∀ i, Tendsto (fun n => eLpNorm
      (ThirdMatrixProduct.orderedJets w t z (directional v (s n)) i - withFirst U i) 2 μ) l (𝓝 0) := by
    intro i
    fin_cases i
    · exact hlim 1
    · exact hlim 4
    · exact hlim 5
    · exact hlim 9
    · exact hlim 7
    · exact hlim 12
    · exact hlim 13
    · exact hlim 15
  have hA := tendsto_thirdJet_smul_eLpNorm μ hdr hdc w t z hmA hsA hlimA
  have hB := tendsto_thirdJet_smul_eLpNorm μ hr hc w t z hmB hsB hlimB
  have hmsA : ∀ᶠ n in l, MemLp
      (directional z (directional t (directional w (fun x => directional v r x • s n x)))) 2 μ := by
    filter_upwards [hsA] with n hn
    exact MemLp.ae_eq (Eventually.of_forall fun x => (third_smul_rule hdr hn.1 w t z x).symm)
      (memLp_third_expression μ hdr hdc w t z hn.2)
  have hmsB : ∀ᶠ n in l, MemLp
      (directional z (directional t (directional w (fun x => r x • directional v (s n) x)))) 2 μ := by
    filter_upwards [hsB] with n hn
    exact MemLp.ae_eq (Eventually.of_forall fun x => (third_smul_rule hr hn.1 w t z x).symm)
      (memLp_third_expression μ hr hc w t z hn.2)
  have hsum := tendsto_add_eLpNorm μ
    (memLp_third_expression μ hdr hdc w t z hmA)
    (memLp_third_expression μ hr hc w t z hmB) hmsA hmsB hA hB
  apply hsum.congr'
  filter_upwards [hs] with n hn
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [fourth_smul_rule hr hn.1 v w t z x]
  change ThirdMatrixProduct.directional z (ThirdMatrixProduct.directional t
      (ThirdMatrixProduct.directional w (fun y => directional v r y • s n y))) x +
    ThirdMatrixProduct.directional z (ThirdMatrixProduct.directional t
      (ThirdMatrixProduct.directional w (fun y => r y • directional v (s n) y))) x - _ = _
  rw [third_smul_rule hdr hn.1 w t z x, third_smul_rule hr (dir_smooth hn.1 v) w t z x]
  rfl

end IndexTheory.Index.FourthJetScalarMultiplier
