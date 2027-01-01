import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linter

/-!
Pointwise continuous relations survive two ordinary L2 limits.  The proof
chooses one common subsequence and intersects the countably many AE relations.
No finite total measure, integrability of a proposed product, or pointwise
representative of an abstract completion is assumed.
-/
noncomputable section
namespace IndexTheory.Index.LpPointwiseClosure
open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {A F G : Type*} [MeasurableSpace A]
  [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure A}

/-- The graph of an everywhere fiberwise continuous operation is sequentially
closed for ordinary L2 convergence in its two variables. -/
theorem ae_eq_of_tendsto_L2
    {f : ℕ → Lp F 2 μ} {g : ℕ → Lp G 2 μ}
    {f₀ : Lp F 2 μ} {g₀ : Lp G 2 μ}
    (φ : A → F → G) (hφ : ∀ x, Continuous (φ x))
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (heq : ∀ n, (g n : A → G) =ᵐ[μ] fun x => φ x (f n x)) :
    (g₀ : A → G) =ᵐ[μ] fun x => φ x (f₀ x) := by
  obtain ⟨ns,hns,hfae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨ks,hks,hgae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hfae,hgae,ae_all_iff.mpr heq] with x hx hy hxy
  have hleft := hy.congr (fun n => hxy (ns (ks n)))
  have hright := ((hφ x).tendsto (f₀ x)).comp (hx.comp hks.tendsto_atTop)
  exact tendsto_nhds_unique hleft hright

/-- A pointwise identity on a dense original carrier extends through the two
actual continuous L2 maps.  Continuity in the spatial variable is not needed. -/
theorem ae_eq_of_dense
    {S X : Type*} [PseudoMetricSpace X]
    (e : S → X) (hdense : DenseRange e)
    (P : X → Lp F 2 μ) (Q : X → Lp G 2 μ)
    (hP : Continuous P) (hQ : Continuous Q)
    (φ : A → F → G) (hφ : ∀ x, Continuous (φ x))
    (heq : ∀ s, (Q (e s) : A → G) =ᵐ[μ] fun x => φ x (P (e s) x))
    (u : X) : (Q u : A → G) =ᵐ[μ] fun x => φ x (P u x) := by
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  choose sn hsn using hz
  have ht : Tendsto (fun n => e (sn n)) atTop (𝓝 u) :=
    hlim.congr (fun n => (hsn n).symm)
  exact ae_eq_of_tendsto_L2 φ hφ ((hP.tendsto u).comp ht)
    ((hQ.tendsto u).comp ht) (fun n => heq (sn n))

/-- Two successive dense extensions identify a genuine continuous operation
on completed coefficients and completed spinors from its original smooth law.
The resulting pointwise product is not assumed to belong to L2. -/
theorem ae_eq_of_two_dense
    {S T X Y K : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [NormedAddCommGroup K]
    (e : S → X) (f : T → Y) (he : DenseRange e) (hf : DenseRange f)
    (P : X → Lp F 2 μ) (Q : Y → Lp G 2 μ) (R : X → Y → Lp K 2 μ)
    (hP : Continuous P) (hQ : Continuous Q)
    (hR : Continuous (Function.uncurry R))
    (φ : A → F → G → K) (hφ : ∀ x, Continuous (Function.uncurry (φ x)))
    (heq : ∀ s t, (R (e s) (f t) : A → K) =ᵐ[μ]
      fun x => φ x (P (e s) x) (Q (f t) x))
    (u : X) (v : Y) : (R u v : A → K) =ᵐ[μ] fun x => φ x (P u x) (Q v x) := by
  have hfirst (s : S) (v₀ : Y) :
      (R (e s) v₀ : A → K) =ᵐ[μ] fun x => φ x (P (e s) x) (Q v₀ x) :=
    ae_eq_of_dense f hf Q (R (e s)) hQ
      (hR.comp (continuous_const.prodMk continuous_id))
      (fun x z => φ x (P (e s) x) z)
      (fun x => (hφ x).comp (continuous_const.prodMk continuous_id))
      (heq s) v₀
  exact ae_eq_of_dense e he P (fun u₀ => R u₀ v) hP
    (hR.comp (continuous_id.prodMk continuous_const))
    (fun x z => φ x z (Q v x))
    (fun x => (hφ x).comp (continuous_id.prodMk continuous_const))
    (fun s => hfirst s v) u

/-- Once the actual L2 output has been identified AE, the proposed pointwise
expression has L2 membership as a consequence. -/
theorem memLp_of_ae_L2 {g : Lp G 2 μ} {h : A → G}
    (heq : (g : A → G) =ᵐ[μ] h) : MemLp h 2 μ :=
  (memLp_congr_ae heq).mp (Lp.memLp g)

end IndexTheory.Index.LpPointwiseClosure
#lint- only unusedArguments simpNF synTaut
