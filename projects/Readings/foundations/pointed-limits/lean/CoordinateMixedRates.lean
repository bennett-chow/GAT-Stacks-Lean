/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciStructuralDifference

section

/-! # Differential polynomials in the entries of the metric and its inverse -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

/-- The leaves are inverse matrix entries and (possibly differentiated) metric entries.
The first index in the derivative word acts last on the function. -/
inductive Expr (n : ℕ)
  | const (c : ℝ)
  | inverse (i j : Fin n)
  | metric (dirs : List (Fin n)) (i j : Fin n)
  | add (u v : Expr n)
  | mul (u v : Expr n)

namespace Expr
variable {n : ℕ}

def eval (a : Fin n → Fin n → ℝ) (g : List (Fin n) → Fin n → Fin n → ℝ) : Expr n → ℝ
  | .const c => c
  | .inverse i j => a i j
  | .metric dirs i j => g dirs i j
  | .add u v => u.eval a g + v.eval a g
  | .mul u v => u.eval a g * v.eval a g

/-- Highest number of spatial derivatives of an input metric entry. -/
def order : Expr n → ℕ
  | .const _ | .inverse _ _ => 0
  | .metric dirs _ _ => dirs.length
  | .add u v | .mul u v => max u.order v.order

def sub (u v : Expr n) : Expr n := .add u (.mul (.const (-1)) v)

def sum : (m : ℕ) → (Fin m → Expr n) → Expr n
  | 0, _ => .const 0
  | m + 1, f => .add (f 0) (sum m (fun i => f i.succ))

@[simp] theorem eval_sum (a g) (m : ℕ) (f : Fin m → Expr n) :
    (sum m f).eval a g = ∑ i, (f i).eval a g := by
  induction m with
  | zero => simp [sum, eval]
  | succ m ih => rw [sum, eval, ih, Fin.sum_univ_succ]

private theorem order_sum {k : ℕ} (m : ℕ) (f : Fin m → Expr n) (h : ∀ i, (f i).order ≤ k) :
    (sum m f).order ≤ k := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact max_le (h 0) (ih _ fun i => h i.succ)

def inverseVariation (a b : Fin n) (v : Fin n → Fin n → Expr n) : Expr n :=
  .mul (.const (-1)) (sum n fun l => sum n fun m =>
    .mul (.mul (.inverse a l) (v l m)) (.inverse m b))

private theorem order_inverseVariation {k : ℕ} (a b : Fin n) (v : Fin n → Fin n → Expr n)
    (h : ∀ l m, (v l m).order ≤ k) : (inverseVariation a b v).order ≤ k := by
  apply max_le (Nat.zero_le _)
  exact order_sum _ _ fun l => order_sum _ _ fun m => max_le (max_le (Nat.zero_le _) (h l m))
    (Nat.zero_le _)

/-- Ordinary spatial differentiation in a fixed chart direction. -/
def space (d : Fin n) : Expr n → Expr n
  | .const _ => .const 0
  | .inverse i j => inverseVariation i j (.metric [d])
  | .metric dirs i j => .metric (d :: dirs) i j
  | .add u v => .add (space d u) (space d v)
  | .mul u v => .add (.mul (space d u) v) (.mul u (space d v))

theorem order_space (d : Fin n) (u : Expr n) : (u.space d).order ≤ u.order + 1 := by
  induction u with
  | const => exact Nat.zero_le _
  | inverse i j => exact order_inverseVariation i j _ (fun _ _ => le_rfl)
  | metric => exact le_rfl
  | add u v hu hv => simp only [space, order] at *; omega
  | mul u v hu hv => simp only [space, order] at *; omega

def spaceList : List (Fin n) → Expr n → Expr n
  | [], u => u
  | h :: t, u => (spaceList t u).space h

theorem order_spaceList (dirs : List (Fin n)) (u : Expr n) :
    (spaceList dirs u).order ≤ u.order + dirs.length := by
  induction dirs with
  | nil => simp [spaceList]
  | cons h t ih => simpa only [spaceList, List.length_cons, Nat.add_assoc] using
      (order_space h (spaceList t u)).trans (Nat.add_le_add_right ih 1)

def christoffel (i j k : Fin n) : Expr n :=
  .mul (.const (1/2)) (sum n fun l => .mul (.inverse k l)
    ((.add (.metric [i] l j) (.metric [j] l i) : Expr n).sub (.metric [l] i j)))

private theorem order_christoffel (i j k : Fin n) : (christoffel i j k).order ≤ 1 := by
  apply max_le (Nat.zero_le _)
  exact order_sum _ _ (fun _ => by rfl)

/-- The coordinate expression for minus twice Ricci. -/
def velocity (i k : Fin n) : Expr n :=
  .mul (.const (-2)) (sum n fun j => .add
    (((christoffel i k j).space j).sub ((christoffel i j j).space k))
    (sum n fun m => (.mul (christoffel j m j) (christoffel i k m) : Expr n).sub
      (.mul (christoffel k m j) (christoffel i j m))))

private theorem order_sub {k : ℕ} {u v : Expr n} (hu : u.order ≤ k) (hv : v.order ≤ k) :
    (u.sub v).order ≤ k := max_le hu (max_le (Nat.zero_le _) hv)

theorem order_velocity (i k : Fin n) : (velocity i k).order ≤ 2 := by
  apply max_le (Nat.zero_le _)
  apply order_sum
  intro j
  apply max_le
  · exact order_sub ((order_space ..).trans (Nat.add_le_add_right (order_christoffel ..) 1))
      ((order_space ..).trans (Nat.add_le_add_right (order_christoffel ..) 1))
  · apply order_sum
    intro m
    exact order_sub (max_le ((order_christoffel ..).trans (by decide))
      ((order_christoffel ..).trans (by decide))) (max_le
      ((order_christoffel ..).trans (by decide)) ((order_christoffel ..).trans (by decide)))

/-- The Ricci equation determines one more time derivative by the ordinary product rule. -/
def time : Expr n → Expr n
  | .const _ => .const 0
  | .inverse i j => inverseVariation i j velocity
  | .metric dirs i j => spaceList dirs (velocity i j)
  | .add u v => .add u.time v.time
  | .mul u v => .add (.mul u.time v) (.mul u v.time)

theorem order_time (u : Expr n) : u.time.order ≤ u.order + 2 := by
  induction u with
  | const => exact Nat.zero_le _
  | inverse i j => exact order_inverseVariation i j _ order_velocity
  | metric dirs i j =>
    have h := order_spaceList dirs (velocity i j)
    have h' := order_velocity i j
    change (spaceList dirs (velocity i j)).order ≤ dirs.length + 2
    omega
  | add u v hu hv => simp only [time, order] at *; omega
  | mul u v hu hv => simp only [time, order] at *; omega

def mixed (dirs : List (Fin n)) (q : ℕ) (i j : Fin n) : Expr n :=
  spaceList dirs (time^[q] (.metric [] i j))

theorem order_mixed (dirs : List (Fin n)) (q : ℕ) (i j : Fin n) :
    (mixed dirs q i j).order ≤ dirs.length + 2 * q := by
  have h (k : ℕ) : (time^[k] (.metric [] i j : Expr n)).order ≤ 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have ht := order_time (time^[k] (.metric [] i j : Expr n))
      omega
  have hs := order_spaceList dirs (time^[q] (.metric [] i j : Expr n))
  change _ ≤ dirs.length + 2 * q
  exact hs.trans (by simpa only [Nat.add_comm] using Nat.add_le_add_right (h q) dirs.length)
-- End of order_mixed

/-- The constant depends on the differential polynomial and the common bound on its
inputs. Only metric derivatives through the order occurring in that polynomial enter. -/
theorem error_bound (u : Expr n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (a a' : Fin n → Fin n → ℝ)
      (g g' : List (Fin n) → Fin n → Fin n → ℝ) (e : ℝ), 0 ≤ e →
      (∀ i j, |a i j| ≤ B ∧ |a' i j| ≤ B ∧ |a i j - a' i j| ≤ e) →
      (∀ d, d.length ≤ u.order → ∀ i j,
        |g d i j| ≤ B ∧ |g' d i j| ≤ B ∧ |g d i j - g' d i j| ≤ e) →
      |u.eval a g| ≤ A ∧ |u.eval a' g'| ≤ A ∧ |u.eval a g - u.eval a' g'| ≤ C * e := by
  induction u with
  | const c =>
    refine ⟨|c|, 0, abs_nonneg _, le_rfl, ?_⟩
    simp [eval]
  | inverse i j =>
    refine ⟨B, 1, hB, zero_le_one, ?_⟩
    intro a a' g g' e _ h _
    simpa only [eval, one_mul] using h i j
  | metric d i j =>
    refine ⟨B, 1, hB, zero_le_one, ?_⟩
    intro a a' g g' e _ _ h
    simpa only [eval, one_mul] using h d le_rfl i j
  | add u v hu hv =>
    obtain ⟨A,C,hA,hC,hu⟩ := hu
    obtain ⟨D,L,hD,hL,hv⟩ := hv
    refine ⟨A + D,C + L,add_nonneg hA hD,add_nonneg hC hL,?_⟩
    intro a a' g g' e he hi hg
    obtain ⟨h₁,h₂,h₃⟩ := hu a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_left ..)))
    obtain ⟨h₄,h₅,h₆⟩ := hv a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_right ..)))
    simp only [eval, add_sub_add_comm (u.eval a g) _ (u.eval a' g'), add_mul]
    exact ⟨(abs_add_le ..).trans (add_le_add h₁ h₄), (abs_add_le ..).trans (add_le_add h₂ h₅),
      (abs_add_le ..).trans (add_le_add h₃ h₆)⟩
  | mul u v hu hv =>
    obtain ⟨A,C,hA,hC,hu⟩ := hu
    obtain ⟨D,L,hD,hL,hv⟩ := hv
    refine ⟨A * D,A * L + C * D,mul_nonneg hA hD,
      add_nonneg (mul_nonneg hA hL) (mul_nonneg hC hD),?_⟩
    intro a a' g g' e he hi hg
    obtain ⟨h₁,h₂,h₃⟩ := hu a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_left ..)))
    obtain ⟨h₄,h₅,h₆⟩ := hv a a' g g' e he hi (fun d hd => hg d (hd.trans (le_max_right ..)))
    simp only [eval, abs_mul]
    refine ⟨mul_le_mul h₁ h₄ (abs_nonneg _) hA, mul_le_mul h₂ h₅ (abs_nonneg _) hA, ?_⟩
    calc
      _ = |u.eval a g * (v.eval a g - v.eval a' g') +
            (u.eval a g - u.eval a' g') * v.eval a' g'| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by
        rw [abs_mul, abs_mul]
        have hz := add_le_add (mul_le_mul h₁ h₆ (abs_nonneg _) hA)
          (mul_le_mul h₃ h₅ (abs_nonneg _) (mul_nonneg hC he))
        linarith only [hz, show A * (L * e) + C * e * D = (A * L + C * D) * e by ring])
-- End of error_bound

end Expr
end RicciFlow.CoordinateJetPolynomials

end
end

section

/-! # Evaluation of coordinate differential polynomials on Riemannian metrics -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

open DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate derivatives of a scalar, in the order specified by the list. -/
def word : List (Fin (Module.finrank ℝ E)) → (E → ℝ) → E → ℝ
  | [], f => f
  | d :: rest, f => partialDeriv d (word rest f)

theorem word_smooth {V : Set E} (hV : IsOpen V) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (dirs : List (Fin (Module.finrank ℝ E))) : ContDiffOn ℝ ∞ (word dirs f) V := by
  induction dirs with
  | nil => exact hf
  | cons d _ ih => exact partialDeriv_contDiffOn_of_isOpen hV ih d

theorem word_congr {V : Set E} (hV : IsOpen V) {f g : E → ℝ} (h : EqOn f g V)
    (dirs : List (Fin (Module.finrank ℝ E))) : EqOn (word dirs f) (word dirs g) V := by
  induction dirs with
  | nil => exact h
  | cons d _ ih =>
    intro y hy
    exact congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E d))
      ((eventuallyEq_of_mem (hV.mem_nhds hy) ih).fderiv_eq)

section Chart
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def onMetric (g : SmoothRiemannianMetric I M) (p : M) (u : Expr (Module.finrank ℝ E))
    (y : E) : ℝ :=
  u.eval (fun i j => chartInvGramOnE g p i j y) (fun dirs i j => word dirs (chartGramOnE g p i j) y)

private theorem metricExpr_smooth (g : SmoothRiemannianMetric I M) (p : M)
    {V : Set E} (ho : IsOpen V) (hV : V ⊆ (extChartAt I p).target)
    (u : Expr (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (onMetric g p u) V := by
  induction u with
  | const => exact contDiffOn_const
  | inverse i j => exact (chartInvGramOnE_contDiffOn g p i j).mono hV
  | metric dirs i j => exact word_smooth ho ((chartGramOnE_contDiffOn g p i j).mono hV) dirs
  | add _ _ hu hv => exact hu.add hv
  | mul _ _ hu hv => exact hu.mul hv

theorem eval_space (g : SmoothRiemannianMetric I M) (p : M) (d : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I p).target) (u : Expr (Module.finrank ℝ E)) :
    onMetric g p (u.space d) y = partialDeriv d (onMetric g p u) y := by
  have hf (P : Expr (Module.finrank ℝ E)) : DifferentiableAt ℝ (onMetric g p P) y :=
    ((metricExpr_smooth g p isOpen_interior interior_subset P).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  induction u with
  | const c =>
    change 0 = (fderiv ℝ (fun _ : E => c) y) _
    simp
  | inverse i j =>
    change _ = partialDeriv d (chartInvGramOnE g p i j) y
    rw [partialDeriv_chartInvGramOnE_eq g p y d i j hy]
    simp only [onMetric, Expr.space, Expr.inverseVariation, Expr.eval, Expr.eval_sum, word,
      neg_one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  | metric dirs i j => rfl
  | add u v hu hv =>
    change onMetric g p (u.space d) y + onMetric g p (v.space d) y =
      (fderiv ℝ (fun z => onMetric g p u z + onMetric g p v z) y) _
    rw [hu, hv, fderiv_fun_add (hf u) (hf v)]
    rfl
  | mul u v hu hv =>
    change onMetric g p (u.space d) y * onMetric g p v y +
      onMetric g p u y * onMetric g p (v.space d) y =
      (fderiv ℝ (fun z => onMetric g p u z * onMetric g p v z) y) _
    rw [hu, hv, fderiv_fun_mul (hf u) (hf v)]
    simp only [partialDeriv, add_apply, smul_apply,
      smul_eq_mul]
    ring

theorem eval_spaceList (g : SmoothRiemannianMetric I M) (p : M)
    (dirs : List (Fin (Module.finrank ℝ E))) (u : Expr (Module.finrank ℝ E)) :
    EqOn (onMetric g p (Expr.spaceList dirs u)) (word dirs (onMetric g p u))
      (interior (extChartAt I p).target) := by
  induction dirs with
  | nil => exact fun _ _ => rfl
  | cons d t ih =>
    intro y hy
    rw [Expr.spaceList, eval_space g p d hy]
    exact word_congr isOpen_interior ih [d] hy

private theorem eval_christoffel (g : SmoothRiemannianMetric I M) (p : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    onMetric g p (Expr.christoffel i j k) = chartChristoffel g p i j k := by
  funext y
  simp only [onMetric, Expr.christoffel, Expr.eval, Expr.eval_sum, Expr.sub, word,
    chartChristoffel_def, neg_one_mul, ← sub_eq_add_neg]
  rfl

theorem eval_velocity (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ interior (extChartAt I p).target) :
    onMetric g p (Expr.velocity i j) y = -2 * chartRicciTensor g p i j y := by
  simp only [onMetric, Expr.velocity, Expr.eval, Expr.eval_sum, Expr.sub, neg_one_mul,
    ← sub_eq_add_neg, chartRicciTensor_def, chartRiemannTensor_def]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (onMetric g p ((Expr.christoffel i j k).space k) y -
    onMetric g p ((Expr.christoffel i k k).space j) y) + _ = _
  simp_rw [eval_space g p _ hy, eval_christoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  change onMetric g p (Expr.christoffel k l k) y * onMetric g p (Expr.christoffel i j l) y -
    onMetric g p (Expr.christoffel j l k) y * onMetric g p (Expr.christoffel i k l) y = _
  simp only [eval_christoffel]
-- End of eval_velocity

end Chart
end RicciFlow.CoordinateJetPolynomials

end
end

section

/-! # Exact, finite-order transfer from a spatial metric difference to mixed derivatives -/

noncomputable section

namespace RicciFlow.CoordinateJetPolynomials

open DifferentialGeometry Filter Set Bundle
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem word_joint {J : Set ℝ} {V : Set E} (hV : IsOpen V)
    {G : ℝ → E → ℝ} (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (dirs : List (Fin (Module.finrank ℝ E))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => word dirs (G z.1) z.2) (J ×ˢ V) := by
  induction dirs with
  | nil => exact hG
  | cons d t ih =>
    exact (ih.fderiv_snd (G := fun s y => word t (G s) y) hV (m := ∞) (by simp)).clm_apply
      contDiffOn_const

private theorem word_commutes {a b : ℝ} (hab : a < b) {V : Set E} (hV : IsOpen V)
    {G : ℝ → E → ℝ} (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V))
    (dirs : List (Fin (Module.finrank ℝ E))) (q : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ y ∈ V, word dirs (fun z => iteratedDerivWithin q (fun s => G s z) (Icc a b) t) y =
      iteratedDerivWithin q (fun s => word dirs (G s) y) (Icc a b) t := by
  induction dirs with
  | nil => exact fun _ _ => rfl
  | cons d h ih =>
    intro y hy
    let J := Icc a b
    let W := fun s z => word h (G s) z
    let L := ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E d)
    have hJ := uniqueDiffOn_Icc hab
    have hacc : J ⊆ closure (interior J) := by
      rw [show J = Icc a b from rfl, interior_Icc, closure_Ioo hab.ne]
    have hW : ContDiffOn ℝ ∞ (Function.uncurry W) (J ×ˢ V) := word_joint hV hG h
    have hc := hW.fderiv_snd hV (m := ∞) (by simp)
    have hs : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (W s) y) J :=
      hc.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht' => ⟨ht', hy⟩)
    have eq := (eventuallyEq_of_mem (hV.mem_nhds hy) ih).fderiv_eq (𝕜 := ℝ)
    change L (fderiv ℝ _ y) = iteratedDerivWithin q (fun s => L (fderiv ℝ (W s) y)) J t
    rw [eq, fderiv_iteratedDerivWithin_time_comm hJ hacc hV q ht hy hW]
    exact (iteratedDerivWithin_clm_comp L ((hs t ht).of_le
      (show (q : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hJ ht).symm

section Geometry
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

private theorem chart_velocity (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (p : M) {y : F} (hy : y ∈ (extChartAt I p).target)
    (i j : Fin (Module.finrank ℝ F)) :
    HasDerivAt (fun s => chartGramOnE (S.base.metric s) p i j y)
      (onMetric (S.base.metric t) p (Expr.velocity i j) y) t := by
  rw [eval_velocity _ _ _ _ ((isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy)]
  have hbase : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I p).map_target hy
  have hh := metricDerivAt S hS ⟨t, ht⟩ ((extChartAt I p).symm y)
    (chartBasisVecFiber (I := I) p i _) (chartBasisVecFiber (I := I) p j _)
  change HasDerivAt (fun s => chartGramOnE (S.base.metric s) p i j y)
    (-2 * metricRicciAt (I := I) (S.base.metric t) ((extChartAt I p).symm y)
      (vec2 (chartBasisVecFiber (I := I) p i _) (chartBasisVecFiber (I := I) p j _))) t at hh
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_chartBasisVec_alpha_eq _ p i j hbase,
    (extChartAt I p).right_inv hy] at hh
  exact hh

private theorem chart_inverse_velocity (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (p : M) {y : F}
    (hy : y ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ F)) :
    HasDerivAt (fun s => chartInvGramOnE (S.base.metric s) p i j y)
      (onMetric (S.base.metric t) p (Expr.inverseVariation i j Expr.velocity) y) t := by
  let x := (extChartAt I p).symm y
  have hx := extChartAt_symm_mem_trivializationAt_baseSet (I := I) p hy
  let b := chartBasisFamily (I := I) p hx
  let v := fun a l => onMetric (S.base.metric t) p (Expr.velocity a l) y
  have hd (a l) : HasDerivAt (fun s => (S.base.metric s).inner x (b a) (b l)) (v a l) t := by
    simpa only [b, chartBasisFamily_apply, x, v, chartGramOnE_def, chartGramMatrix_apply] using
      chart_velocity S hS ht p hy a l
  have hh := hasDerivAt_basisInvMetric S.base.metric v b hd i j
  have he (s a l) : basisInvMetric (I := I) (S.base.metric s) x b a l =
      chartInvGramOnE (S.base.metric s) p a l y := by
    have he' := congrFun (curvatureJetPolynomialValues_eq_chart S 0 s p hx) (Sum.inl (a,l))
    exact he'
  change HasDerivAt (fun s => basisInvMetric (I := I) (S.base.metric s) x b i j)
    (-(∑ a, ∑ l, basisInvMetric (I := I) (S.base.metric t) x b i a * v a l *
      basisInvMetric (I := I) (S.base.metric t) x b l j)) t at hh
  simp only [he] at hh
  simpa only [onMetric, Expr.inverseVariation, Expr.eval, Expr.eval_sum, neg_one_mul, v] using hh

private theorem hasDerivWithin_word_velocity (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    (dirs : List (Fin (Module.finrank ℝ F))) (i j : Fin (Module.finrank ℝ F))
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target) :
    HasDerivWithinAt (fun s => word dirs (chartGramOnE (S.base.metric s) p i j) y)
      (onMetric (S.base.metric t) p (Expr.spaceList dirs (Expr.velocity i j)) y) (Icc a b) t := by
  let V := (extChartAt I p).target
  let G := fun s => chartGramOnE (S.base.metric s) p i j
  have ho : IsOpen V := isOpen_extChartAt_target p
  have hg : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V) :=
    chartGramOnE_joint_contDiffOn S.base.metric _ (hS.smoothMetric.metricCLMSection_contMDiffOn hr)
      p i j
  have hw := word_joint ho hg dirs
  have hsm : ContDiffOn ℝ ∞ (fun s => word dirs (G s) y) (Icc a b) :=
    hw.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs, hy⟩)
  have hdiff := (hsm.differentiableOn (by simp)) t ht
  convert hdiff.hasDerivWithinAt using 1
  rw [← iteratedDerivWithin_one, ← word_commutes hab ho hg dirs 1 ht y hy]
  have he := eval_spaceList (S.base.metric t) p dirs (Expr.velocity i j)
    ((ho.interior_eq.symm ▸ hy) : y ∈ interior V)
  refine he.trans (word_congr ho ?_ dirs hy)
  intro z hz
  change _ = iteratedDerivWithin 1 (fun s => G s z) _ t
  rw [iteratedDerivWithin_one]
  exact ((chart_velocity S hS (hr ht) p hz i j).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)).symm

theorem onMetric_time (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target)
    (u : Expr (Module.finrank ℝ F)) :
    HasDerivWithinAt (fun s => onMetric (S.base.metric s) p u y)
      (onMetric (S.base.metric t) p u.time y) (Icc a b) t := by
  induction u with
  | const c => exact hasDerivWithinAt_const t _ c
  | inverse i j => exact (chart_inverse_velocity S hS (hr ht) p hy i j).hasDerivWithinAt
  | metric dirs i j => exact hasDerivWithin_word_velocity S hS hab hr p dirs i j ht hy
  | add U V hU hV => exact hU.fun_add hV
  | mul U V hU hV => exact hU.fun_mul hV

/-- Each mixed derivative in a fixed coordinate chart is the indicated polynomial of
the inverse metric and ordinary spatial derivatives of the metric on its regular window. -/
theorem mixed_metric_polynomial (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hr : Icc a b ⊆ D.regular) (p : M)
    (dirs : List (Fin (Module.finrank ℝ F))) (q : ℕ) (i j : Fin (Module.finrank ℝ F))
    {t : ℝ} (ht : t ∈ Icc a b) {y : F} (hy : y ∈ (extChartAt I p).target) :
    word dirs (fun z => iteratedDerivWithin q
      (fun s => chartGramOnE (S.base.metric s) p i j z) (Icc a b) t) y =
      onMetric (S.base.metric t) p (Expr.mixed dirs q i j) y := by
  have h (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (z : F) (hz : z ∈ (extChartAt I p).target) :
      iteratedDerivWithin k (fun u => chartGramOnE (S.base.metric u) p i j z) (Icc a b) s =
        onMetric (S.base.metric s) p (Expr.time^[k] (.metric [] i j)) z := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDerivWithin_succ, Function.iterate_succ_apply']
      exact ((onMetric_time S hS hab hr p hs hz (Expr.time^[k] (.metric [] i j))).congr
        (fun v hv => ih v hv) (ih s hs)).derivWithin (uniqueDiffOn_Icc hab s hs)
  have ho := isOpen_extChartAt_target (I := I) p
  exact (word_congr ho (fun z hz => h q t ht z hz) dirs hy).trans
    (eval_spaceList _ _ _ _ (ho.interior_eq.symm ▸ hy)).symm
-- End of mixed_metric_polynomial

private theorem abs_sum_fin_le {n : ℕ} (f : Fin n → ℝ) {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ n * c := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- On any two genuine regular Ricci flows, a bound e on spatial metric component
differences through r+2q gives C e on this fixed-coordinate mixed metric derivative.
Upper bounds on both inverse matrices and those metric derivatives determine C.
There is no time derivative or inverse difference assumption. -/
theorem mixed_coordinate_error_bound
    (dirs : List (Fin (Module.finrank ℝ F))) (q : ℕ) (i j : Fin (Module.finrank ℝ F))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D₁ D₂ : RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) D₁) (U : SolutionOn (I := I) (M := M) D₂),
      IsSolutionOn S → IsSolutionOn U → ∀ {a b : ℝ}, a < b →
      Icc a b ⊆ D₁.regular → Icc a b ⊆ D₂.regular → ∀ (p : M) {y : F},
      y ∈ (extChartAt I p).target → ∀ {t : ℝ}, t ∈ Icc a b → ∀ (e : ℝ), 0 ≤ e →
      let g := S.base.metric t
      let h := U.base.metric t
      (∀ l m, |chartInvGramOnE g p l m y| ≤ B ∧ |chartInvGramOnE h p l m y| ≤ B) →
      (∀ d : List (Fin (Module.finrank ℝ F)), d.length ≤ dirs.length + 2*q → ∀ l m,
        |word d (chartGramOnE g p l m) y| ≤ B ∧ |word d (chartGramOnE h p l m) y| ≤ B ∧
        |word d (chartGramOnE g p l m) y - word d (chartGramOnE h p l m) y| ≤ e) →
      |word dirs (fun z => iteratedDerivWithin q
          (fun s => chartGramOnE (S.base.metric s) p i j z) (Icc a b) t) y -
        word dirs (fun z => iteratedDerivWithin q
          (fun s => chartGramOnE (U.base.metric s) p i j z) (Icc a b) t) y| ≤ C * e := by
  let n := Module.finrank ℝ F
  let k : ℝ := n * (n * (B * B))
  let d := max 1 k
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left ..)
  obtain ⟨_, C, _, hC, hP⟩ := (Expr.mixed dirs q i j).error_bound B hB
  refine ⟨C * d, mul_nonneg hC hd, ?_⟩
  intro D₁ D₂ S U hS hU a b hab hr₁ hr₂ p y hy t ht e he
  dsimp only
  intro hi hg
  rw [mixed_metric_polynomial S hS hab hr₁, mixed_metric_polynomial U hU hab hr₂] <;>
    try assumption
  let g := S.base.metric t
  let h := U.base.metric t
  have he' : e ≤ d * e := le_mul_of_one_le_left he (le_max_left ..)
  have hi' (l m : Fin n) :
      |chartInvGramOnE g p l m y - chartInvGramOnE h p l m y| ≤ d * e := by
    rw [Spectral.DeTurckCoefficients.invGramOnE_sub_eq g h p l m
      ((isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy)]
    have hbound (v w : Fin n) :
        |chartInvGramOnE g p l w y * (chartGramOnE h p w v y - chartGramOnE g p w v y) *
          chartInvGramOnE h p v m y| ≤ B * e * B := by
      rw [abs_mul, abs_mul, abs_sub_comm (chartGramOnE h p w v y)]
      apply mul_le_mul _ (hi v m).2 (abs_nonneg _) (mul_nonneg hB he)
      exact mul_le_mul (hi l w).1 (hg [] (Nat.zero_le _) w v).2.2 (abs_nonneg _) hB
    calc
      _ ≤ (n : ℝ) * (n * (B * e * B)) :=
        abs_sum_fin_le _ (fun v => abs_sum_fin_le _ (hbound v))
      _ = k * e := by dsimp [k]; ring
      _ ≤ d * e := mul_le_mul_of_nonneg_right (le_max_right ..) he
  have hresult := hP (fun l m => chartInvGramOnE g p l m y)
    (fun l m => chartInvGramOnE h p l m y)
    (fun w l m => word w (chartGramOnE g p l m) y)
    (fun w l m => word w (chartGramOnE h p l m) y) (d*e) (mul_nonneg hd he)
    (fun l m => ⟨(hi l m).1, (hi l m).2, hi' l m⟩)
    (fun w hw l m => by
      obtain ⟨h₁,h₂,h₃⟩ := hg w (hw.trans (Expr.order_mixed ..)) l m
      exact ⟨h₁,h₂,h₃.trans he'⟩)
  simpa only [onMetric, g, h, mul_assoc] using hresult.2.2
-- End of mixed_coordinate_error_bound

end Geometry
end RicciFlow.CoordinateJetPolynomials

end
end
