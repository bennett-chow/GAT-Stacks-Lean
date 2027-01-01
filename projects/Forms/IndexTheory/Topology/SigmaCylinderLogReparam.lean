import IndexTheory.Topology.SigmaCollarOrientation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time reparametrizations of a disjoint-union cylinder

On `(Σ i, X i) × ℝ`, the map `(x, s) ↦ (x, (T + b_i) eˢ − b_i)` (with `i` the component of `x`) is a
smooth partial diffeomorphism onto `{(x, t) | t + b_i > 0}`. It turns the collar parameter
`t = r − b_i` of an end into the logarithmic coordinate `s = log r − log (T + b_i)`, centred at the
slice `t = T`.
-/

noncomputable section

open Set Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace SigmaCylinder

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

variable {ι : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
  [∀ i, IsManifold (𝓡 3) ∞ (X i)]

omit [∀ i, IsManifold (𝓡 3) ∞ (X i)] in
/-- A fibrewise smooth time map that depends on the component only through its index is smooth. -/
theorem contMDiffOn_fiber (f : ι → ℝ → ℝ) (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i)) :
    ContMDiffOn IR IR ∞ (fun q : (Σ i, X i) × ℝ => (q.1, f q.1.1 q.2)) {q | q.2 ∈ U q.1.1} := by
  intro q hq
  set i := q.1.1
  have hW : (Sigma.fst ⁻¹' {i} : Set (Σ j, X j)) ×ˢ U i ∈ 𝓝 q :=
    prod_mem_nhds ((isOpen_sigma_fst_preimage {i}).mem_nhds rfl) ((hU i).mem_nhds hq)
  have hev : (fun q' : (Σ j, X j) × ℝ => (q'.1, f q'.1.1 q'.2)) =ᶠ[𝓝 q]
      fun q' => (q'.1, f i q'.2) := by
    filter_upwards [hW] with q' hq'
    have : q'.1.1 = i := hq'.1
    rw [this]
  have hfi : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (f i) q.2 :=
    ((hf i).contDiffAt ((hU i).mem_nhds hq)).contMDiffAt
  have h1 : ContMDiffAt IR IR ∞ (fun q' : (Σ j, X j) × ℝ => (q'.1, f i q'.2)) q :=
    contMDiffAt_fst.prodMk (hfi.comp q contMDiffAt_snd)
  exact (h1.congr_of_eventuallyEq hev).contMDiffWithinAt

omit [∀ i, ChartedSpace E3 (X i)] [∀ i, IsManifold (𝓡 3) ∞ (X i)] in
theorem continuous_index (b : ι → ℝ) :
    Continuous fun q : (Σ i, X i) × ℝ => b q.1.1 :=
  show Continuous ((fun x : Σ i, X i => b x.1) ∘ Prod.fst) from
    (continuous_sigma fun i => (continuous_const : Continuous fun _ : X i => b i)).comp continuous_fst

/-- **The logarithmic reparametrization** `(x, s) ↦ (x, (T + b_i) eˢ − b_i)`. -/
def logReparam (T : ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < T + b i) :
    PartialDiffeomorph IR IR ((Σ i, X i) × ℝ) ((Σ i, X i) × ℝ) ∞ where
  toFun q := (q.1, (T + b q.1.1) * Real.exp q.2 - b q.1.1)
  invFun q := (q.1, Real.log (q.2 + b q.1.1) - Real.log (T + b q.1.1))
  source := univ
  target := {q | 0 < q.2 + b q.1.1}
  map_source' q _ := by
    change 0 < (T + b q.1.1) * Real.exp q.2 - b q.1.1 + b q.1.1
    rw [sub_add_cancel]
    exact mul_pos (hb _) (Real.exp_pos _)
  map_target' _ _ := mem_univ _
  left_inv' q _ := by
    change (q.1, Real.log ((T + b q.1.1) * Real.exp q.2 - b q.1.1 + b q.1.1) -
      Real.log (T + b q.1.1)) = q
    rw [sub_add_cancel, Real.log_mul (hb _).ne' (Real.exp_pos _).ne', Real.log_exp,
      add_sub_cancel_left]
  right_inv' q hq := by
    have hq' : 0 < q.2 + b q.1.1 := hq
    change (q.1, (T + b q.1.1) * Real.exp (Real.log (q.2 + b q.1.1) - Real.log (T + b q.1.1)) -
      b q.1.1) = q
    rw [Real.exp_sub, Real.exp_log hq', Real.exp_log (hb _), mul_div_cancel₀ _ (hb _).ne',
      add_sub_cancel_right]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_snd.add (continuous_index b))
  contMDiffOn_toFun := by
    have h := contMDiffOn_fiber (X := X) (fun i s => (T + b i) * Real.exp s - b i)
      (fun _ => univ) (fun _ => isOpen_univ)
      (fun i => ((contDiff_const.mul Real.contDiff_exp).sub contDiff_const).contDiffOn)
    simpa using h
  contMDiffOn_invFun := by
    have h := contMDiffOn_fiber (X := X)
      (fun i t => Real.log (t + b i) - Real.log (T + b i)) (fun i => Ioi (-b i))
      (fun _ => isOpen_Ioi) (fun i => by
        refine ContDiffOn.sub ?_ contDiffOn_const
        refine (Real.contDiffOn_log.comp (contDiff_id.add contDiff_const).contDiffOn ?_)
        intro t ht
        have : -b i < t := ht
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith)
    refine h.congr_mono (fun q _ => rfl) ?_
    intro q hq
    have : 0 < q.2 + b q.1.1 := hq
    change -b q.1.1 < q.2
    linarith

omit [∀ i, IsManifold (𝓡 3) ∞ (X i)] in
theorem logReparam_apply (T : ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < T + b i) (q : (Σ i, X i) × ℝ) :
    logReparam T b hb q = (q.1, (T + b q.1.1) * Real.exp q.2 - b q.1.1) := rfl

end SigmaCylinder

end IndexTheory
