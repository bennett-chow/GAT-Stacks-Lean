import IndexTheory.Index.LpPointwiseClosure
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.FiniteLpPointwiseClosure
open Filter MeasureTheory Set
open scoped Topology ENNReal
variable {A ι : Type*} [MeasurableSpace A] [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] {μ : Measure A}

/-- Finitely many actual L2 limits admit one common almost-everywhere
subsequence. The fiber types may differ; no product Lp carrier is assumed. -/
theorem exists_common_subsequence
    {f : ∀ i, ℕ → Lp (F i) 2 μ} {f₀ : ∀ i, Lp (F i) 2 μ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (f₀ i))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => f i (ns n) x) atTop (𝓝 (f₀ i x)) := by
  classical
  have hfinite (s : Finset ι) :
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ i ∈ s, ∀ᵐ x ∂μ,
          Tendsto (fun n => f i (ns n) x) atTop (𝓝 (f₀ i x)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ns, hns, hae⟩ := ih
      obtain ⟨ks, hks, hki⟩ :=
        (tendstoInMeasure_of_tendsto_Lp ((hf i).comp hns.tendsto_atTop)).exists_seq_tendsto_ae
      refine ⟨ns ∘ ks, hns.comp hks, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hki
      · filter_upwards [hae j hj] with x hx
        exact hx.comp hks.tendsto_atTop
  obtain ⟨ns, hns, hae⟩ := hfinite Finset.univ
  exact ⟨ns, hns, ae_all_iff.mpr (fun i => hae i (Finset.mem_univ i))⟩

/-- A continuous pointwise expression in finitely many actual L2 inputs
survives their common L2 limit. No pointwise-product integrability is assumed. -/
theorem ae_eq_of_tendsto_L2
    {G : Type*} [NormedAddCommGroup G]
    {f : ∀ i, ℕ → Lp (F i) 2 μ} {f₀ : ∀ i, Lp (F i) 2 μ}
    {g : ℕ → Lp G 2 μ} {g₀ : Lp G 2 μ}
    (φ : A → (∀ i, F i) → G) (hφ : ∀ x, Continuous (φ x))
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (f₀ i)))
    (hg : Tendsto g atTop (𝓝 g₀))
    (heq : ∀ n, (g n : A → G) =ᵐ[μ] fun x => φ x (fun i => f i n x)) :
    (g₀ : A → G) =ᵐ[μ] fun x => φ x (fun i => f₀ i x) := by
  obtain ⟨ns, hns, hfae⟩ := exists_common_subsequence hf
  obtain ⟨ks, hks, hgae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hfae, hgae, ae_all_iff.mpr heq] with x hx hy hxy
  have hleft := hy.congr (fun n => hxy (ns (ks n)))
  have hinputs : Tendsto (fun n i => f i (ns (ks n)) x) atTop
      (𝓝 (fun i => f₀ i x)) :=
    tendsto_pi_nhds.mpr (fun i => (hx i).comp hks.tendsto_atTop)
  exact tendsto_nhds_unique hleft (((hφ x).tendsto _).comp hinputs)

/-- One original dense carrier supplies all input sequences simultaneously.
The completed values remain the supplied ordinary L2 maps. -/
theorem ae_eq_of_dense
    {S X G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup G]
    (e : S → X) (hdense : DenseRange e)
    (P : ∀ i, X → Lp (F i) 2 μ) (Q : X → Lp G 2 μ)
    (hP : ∀ i, Continuous (P i)) (hQ : Continuous Q)
    (φ : A → (∀ i, F i) → G) (hφ : ∀ x, Continuous (φ x))
    (heq : ∀ s, (Q (e s) : A → G) =ᵐ[μ]
      fun x => φ x (fun i => P i (e s) x))
    (u : X) : (Q u : A → G) =ᵐ[μ] fun x => φ x (fun i => P i u x) := by
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  choose sn hsn using hz
  have ht : Tendsto (fun n => e (sn n)) atTop (𝓝 u) :=
    hlim.congr (fun n => (hsn n).symm)
  exact ae_eq_of_tendsto_L2 φ hφ (fun i => ((hP i).tendsto u).comp ht)
    ((hQ.tendsto u).comp ht) (fun n => heq (sn n))
end IndexTheory.Index.FiniteLpPointwiseClosure
#lint- only unusedArguments simpNF synTaut
