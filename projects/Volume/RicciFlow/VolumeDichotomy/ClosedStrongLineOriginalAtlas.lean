/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineOriginalWindowIdentities
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasValues
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasOverlap
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # A compatible signed splitting coordinate on the original countable atlas

Refine one sequence of original physical rows simultaneously on all members
and all the selected time subintervals. The same scalar field is evaluated
on both sides of each chart overlap, even when its representatives move.
-/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] borelOf

/-- One choice of signed coordinates on the closed flows and one further
extraction for a countable collection of original chart windows. The smooth
limits, all their jets and all three splitting identities agree with the same
original data. Their values agree on every spacetime overlap. -/
theorem closedStrongLine_rigid_field_on_countable_original_atlas
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    ∀ (s : ℕ → ℕ) (hs : StrictMono s),
    let P := (X.closedNoncollapsedPresentation hh g hg p L hN).subsequence s hs.tendsto_atTop
    ∀ {a b : ℝ}, b ≤ h →
      (∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b) →
      ∀ (σ : ℕ → ℕ), StrictMono σ →
      ∀ (ι : Type*) [Countable ι]
        (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅)
        (W : ∀ k, Opens (K k).lim.Carrier) [∀ k, Nonempty (W k)] [∀ k, SigmaCompactSpace (W k)]
        (l₀ r₀ l r : ι → ℝ), (∀ k, l k ∈ Ioo (l₀ k) (r₀ k)) → (∀ k, r k ∈ Ioo (l₀ k) (r₀ k)) →
        (∀ k, l k < r k) → (∀ k, r₀ k < h) → (∀ k, Ioo (l₀ k) (r₀ k) ⊆ (K k).lim.times) →
        let D k := Ioo (l k) (r k) ×ˢ (W k : Set (K k).lim.Carrier)
        let V k := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (K k).lim.dim))))
        let F k i := pullFun ((K k).chart i) ((K k).toCarrier i)
          (fun z => y (X.seq (s (σ i))) 0 z.time z.point.val)
        ∃ (τ : ℕ → ℕ) (v : ∀ k, ℝ × (K k).lim.Carrier → ℝ), StrictMono τ ∧
          (∀ k, ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
            TendstoLocallyUniformlyOn (fun i => F k (τ i)) (v k) atTop (D k) ∧
            (∀ c : OpenPartialHomeomorph (ℝ × (K k).lim.Carrier) (ℝ × V k),
              ContMDiffOn 𝓘(ℝ, ℝ × V k) (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) ∞ c.symm c.target →
              MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D k)
                (fun i z => F k (τ i) (c.symm z)) (fun z => v k (c.symm z))) ∧
            ∀ t ∈ Ioo (l k) (r k), ∀ x : W k,
              let m := ((K k).lim.metric t).restrictOpen (W k)
              let u (p : W k) := v k (t,p.val)
              normGradSqFun m u x = 1 ∧ hessTensorAt m u x = 0 ∧
                HasDerivAt (fun q => v k (q,x.val)) 0 t) ∧
          ∀ i j t (x : W i) (z : W j), (t ∈ Ioo (l i) (r i)) → (t ∈ Ioo (l j) (r j)) →
            ∀ (hi : t ∈ (K i).lim.times) (hj : t ∈ (K j).lim.times),
              (K i).lim.toSpaceTime (x.val, ⟨t,hi⟩) = (K j).lim.toSpaceTime (z.val, ⟨t,hj⟩) →
                v i (t,x.val) = v j (t,z.val) := by
  classical
  intro H hspl
  obtain ⟨y, hy, hlocal⟩ :=
    closedStrongLine_exists_rigid_signed_limit_on_original_windows hh g hg p hδ hlim hspl
  refine ⟨y, hy, ?_⟩
  intro hN X s hs P a b hbh htimes σ hσ ι _ K W _ _ l₀ r₀ l r hl hr hlr hrh hwide D V F
  let C (k : ι) := {c : OpenPartialHomeomorph (ℝ × (K k).lim.Carrier) (ℝ × V k) //
    ContMDiffOn 𝓘(ℝ, ℝ × V k) (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) ∞ c.symm c.target}
  let U (k : ι) (c : C k) := c.val.target ∩ c.val.symm ⁻¹' D k
  let E' (k : ι) (c : C k) := (c.val.symm : (ℝ × V k) → (ℝ × (K k).lim.Carrier))
  let P' (k : ι) (v : ℝ × (K k).lim.Carrier → ℝ) :=
    ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k).lim.dim)) 𝓘(ℝ) ∞ v (D k) ∧
      ∀ t ∈ Ioo (l k) (r k), ∀ x : W k, let m := ((K k).lim.metric t).restrictOpen (W k)
        let u (p : W k) := v (t,p.val)
        normGradSqFun m u x = 1 ∧ hessTensorAt m u x = 0 ∧ HasDerivAt (fun q => v (q,x.val)) 0 t
  obtain ⟨τ, hτ, h⟩ := closedLine_common_signed_values_and_jets D U E' F P' (by
    intro k ρ hρ
    let A := ((K k).comp hρ).ofMapMap
    let W₁ : Opens A.lim.Carrier := W k
    let : Nonempty W₁ := inferInstanceAs (Nonempty (W k))
    let : SigmaCompactSpace W₁ := inferInstanceAs (SigmaCompactSpace (W k))
    obtain ⟨θ, v, hθ, hv, hval, hjet, hrigid⟩ := hlocal hN X s hs hbh htimes (σ ∘ ρ)
      (hσ.comp hρ) A W₁ (hl k) (hr k) (hlr k) (hrh k) (hwide k)
    exact ⟨θ, hθ, v, ⟨hv, hrigid⟩, hval, fun c => hjet c.val c.property⟩)
  choose v hreg hval hjet using h
  refine ⟨τ, v, hτ, (fun k => ⟨(hreg k).1, hval k, fun c hc => hjet k ⟨c,hc⟩, (hreg k).2⟩), ?_⟩
  intro i j t x z hti htj hKi hKj heq
  have hx : (t,x.val) ∈ D i := ⟨hti,x.property⟩
  have hz : (t,z.val) ∈ D j := ⟨htj,z.property⟩
  exact closedLine_signed_limits_eq_on_chart_overlap (K i) (K j)
    (fun n z => y (X.seq (s (σ n))) 0 z.time z.point.val) hτ x.val z.val t hKi hKj heq
    (isOpen_Ioo.prod (W j).isOpen) hz (v i (t,x.val)) (v j) ((hreg j).1.continuousOn _ hz)
    ((hval i).tendsto_at hx) (hval j)

end RicciFlow.VolumeDichotomy
