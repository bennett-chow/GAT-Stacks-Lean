import IndexTheory.Index.C2WeightedGraph
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.C2Carleman
open Set Filter MeasureTheory C2WeightedGraph WeightedDivergence WeightedDivergenceEnergy
  ConvexifiedWeightEnergy ExponentialPrincipal
open scoped ContDiff Topology InnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- Extend the genuine weighted estimate to actual C2 inputs. A single
lambda, C and threshold precede all tau and tests. The test support lies in
the interior of the SAME compact coefficient set, so the constructed smooth
family stays in that set and the constants are never changed with tau. -/
theorem exists_c2_test_carleman [FiniteDimensional ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (ell m : ℝ) (hell : 0 < ell) (hm : 0 < m)
    (hEll : ∀ x ∈ K, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j)
    (henergy : ∀ x ∈ K, m ≤ energy G dirs f x) :
    ∃ lam C T : ℝ, 0 < lam ∧ 0 < C ∧ 0 < T ∧
      ∀ τ : ℝ, T ≤ τ → ∀ w : E → F, ContDiff ℝ 2 w → tsupport w ⊆ interior K →
      Integrable (fun x => ‖weighted G dirs (negativeExponential f lam) τ w x‖^2) volume ∧
      Integrable (fun x => ∑ i, ‖fderiv ℝ w x (dirs i)‖^2) volume ∧
      Integrable (fun x => ‖w x‖^2) volume ∧
      τ*(∫ x, ∑ i, ‖fderiv ℝ w x (dirs i)‖^2) + τ^3*(∫ x, ‖w x‖^2) ≤
        C*(∫ x, ‖weighted G dirs (negativeExponential f lam) τ w x‖^2) := by
  obtain ⟨lam,C,T,hlam,hC,hT,hcar⟩ :=
    SmoothTestCarleman.exists_smooth_test_carleman (F := F)
      hΩ hK hKΩ G dirs hG hGs f hf ell m hell hm hEll henergy
  refine ⟨lam,C,T,hlam,hC,hT,?_⟩
  intro τ hτ w hw hs
  have hsK : tsupport w ⊆ K := hs.trans interior_subset
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hsK
  have hφ : ContDiff ℝ ∞ (negativeExponential f lam) := by
    exact (contDiff_const.mul hf).exp.neg
  have hiQ := (weighted_memLp hK hΩ hKΩ G dirs hG hGs
    (negativeExponential f lam) hφ τ w hw hsK).norm.integrable_sq
  have hiD (i : Fin d) : Integrable (fun x => ‖fderiv ℝ w x (dirs i)‖^2) volume :=
    (((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hwc.fderiv_apply ℝ (dirs i)) (p := 2) (μ := volume)).norm.integrable_sq
  have hiV := (hw.continuous.memLp_of_hasCompactSupport hwc (p := 2) (μ := volume)).norm.integrable_sq
  refine ⟨hiQ,integrable_finsetSum Finset.univ (fun i _ => hiD i),hiV,?_⟩
  obtain ⟨v,ε₀,hε₀,L,hL,hKL,hLΩ,hv,hQ,hD,hV⟩ :=
    exists_supported_energy_approximation hwc isOpen_interior hs G
      (fun x hx i j => hG x (hKΩ (interior_subset hx)) i j) hGs
      (negativeExponential f lam) hφ τ w hw Subset.rfl
  apply le_of_tendsto_of_tendsto ((hD.const_mul τ).add (hV.const_mul (τ^3))) (hQ.const_mul C)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
  exact (hcar τ hτ (v ε) (hv ε hε hεlt).1
    (((hv ε hε hεlt).2.trans hLΩ).trans interior_subset)).2.2.2

end IndexTheory.Index.C2Carleman
#lint- only unusedArguments simpNF synTaut
