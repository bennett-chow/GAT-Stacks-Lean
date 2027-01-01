/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineNativeCompactCovariance
import RicciFlow.VolumeDichotomy.ClosedOriginalSignedJetsOnWholePhysicalCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange

/-! # Compact Fourier covariance for the selected signed height at every regular pole -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The one signed height extracted from the original chart bands controls the
mixed covariance of every compact test at each regular atlas pole. -/
theorem closedStrongLine_compact_covariance_of_prescribed_height
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ι : Type*) [Countable ι]
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
      let D (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ) ×ˢ (univ : Set (K k.1).lim.Carrier)
      let F (k : A) i := pullFun ((K k.1).chart i) ((K k.1).toCarrier i)
        (fun z => y (X.seq (σ i)) 0 z.time z.point.val)
      let S (k : A) := {p : (K k.1).lim.Carrier × (K k.1).lim.times | ((p.2 : ℝ), p.1) ∈ D k}
      ∀ (τ : ℕ → ℕ) (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ)
        (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ), StrictMono τ →
        (∀ k, ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
          TendstoLocallyUniformlyOn (fun i => F k (τ i)) (v k) atTop (D k) ∧
          (∀ c : OpenPartialHomeomorph (ℝ × (K k.1).lim.Carrier)
              (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
                (EuclideanSpace ℝ (Fin (K k.1).lim.dim))))),
            ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (K k.1).lim.dim)))))
              (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) ∞ c.symm c.target →
            MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D k)
              (fun i z => F k (τ i) (c.symm z)) (fun z => v k (c.symm z))) ∧
          ∀ p ∈ S k, u ((K k.1).lim.toSpaceTime p) = v k (p.2, p.1)) →
        let I := (P.originalOpenPairs none).times
        let T := (P.originalOpenPairs none).flow
        let n := Module.finrank ℝ E
        let V (s : I) := P.originalAtlasSliceDomain σ K s n
        let e (s : I) (x : V s) := SliceManifold.toSlice (F := T) s.2 x.val
        let w (s : I) (x : V s) := u (x.val : T.regularPart)
        let g' (s : I) := (SliceManifold.metric T s n).restrictOpen (V s)
        let _ (s : I) : MeasurableSpace (V s) := borel (V s)
        ∀ (s t : I) (hst : s < t) (p₀ : V t),
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (w s) → T.kernel s t hst.le (e t p₀) (range (e s)) = 1 →
          let μ := (T.kernel s t hst.le (e t p₀)).comap (e s)
          let law := gaussianReal (w t p₀) (2 * Real.toNNReal ((t : ℝ) - s))
          ∀ k θ : ℝ, ∀ f : V s → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
            |(∫ x, f x ∂μ)*(∫ z, Real.cos (k*z-θ) ∂law) - ∫ x, f x*Real.cos (k*w s x-θ) ∂μ| ≤
              (2 * |k| * ((t : ℝ) - s)) * ∫ x, |(g' s).inner x (gradientFun (g' s) (w s) x)
                (gradientFun (g' s) f x)| ∂μ := by
  classical
  intro H split hN X P σ hσ ι _ K A D F S τ u v hτ bands I T n V e w g' borels
    s t hst p₀ sw mass μ law k θ f sf cf
  have whole := closedStrongLine_entire_chart_jets_of_prescribed_height hh g hg p hlim y split hN
    X σ hσ ι K τ u v hτ bands
  have hr : e t p₀ ∈ ⋃ i : {j // t.val ∈ interior (K j).lim.times},
      range ((K i.val).lim.slice ⟨t,interior_subset i.property⟩) :=
    (P.original_atlas_slice_range σ K t rfl).le ⟨p₀,rfl⟩
  obtain ⟨j,q,hq⟩ := mem_iUnion.mp hr
  have conc := (X.bounds _ Subset.rfl).concentrated
  obtain ⟨o,compare⟩ := P.original_strict_past_comparisons_on_fixed_subsequence X.allTimes
    conc σ hσ (fun _ : Unit => K j.val)
  obtain ⟨c,domain,seq,emb⟩ := compare τ hτ () t j.property ⊤ ⟨q,mem_univ _⟩
  let κ (i : ℕ) := i+o
  have hκ : StrictMono κ := strictMono_id.add_const o
  let res := τ ∘ κ
  have hres : StrictMono res := hτ.comp hκ
  let B i := ((K i).comp hres).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := res)
  let lift (x : (K j.val).lim.Carrier) : c.domain := ⟨x,by rw [domain]; trivial⟩
  let later i x := c.embed i (lift x)
  have ltj := whole j.val t j.property q κ hκ later (.of_forall fun i =>
    ⟨(emb i).choose,fun x => (emb i).choose_spec (lift x)⟩)
  let t' : (K j.val).lim.times := ⟨t,interior_subset j.property⟩
  let v' (x : (K j.val).lim.Carrier) := u ((K j.val).lim.toSpaceTime (x,t'))
  have cl := closedLine_locally_uniform_of_slice_jets _ _ ltj.2.2
  let w₀ (x : T.Slice s) := u ⟨s,x⟩
  have coord (r : I) (x : V r) : u ⟨r,e r x⟩ = w r x :=
    congrArg u (SliceManifold.mk_toSlice r.2 x.val)
  have eqs : w₀ ∘ e s = w s := funext (coord s)
  have eqt : v' q = w t p₀ := by
    change u ⟨t,(K j.val).lim.slice t' q⟩ = _
    rw [hq]
    exact coord t p₀
  have hit : (K j.val).lim.slice t' q = e t p₀ := hq
  have full : T.kernel s t hst.le ((K j.val).lim.slice t' q) (range (e s)) = 1 := by
    rw [hit]
    exact mass
  have atPole := closedStrongLine_compact_covariance_at_compared_regular_pole hh g hg p hlim y
    split hN X (σ ∘ res) (hσ.comp hres) (B j.val) s t' hst q v' ltj.1.continuous c seq emb
    (cl.comp (Subtype.val : c.domain → (K j.val).lim.Carrier) continuous_subtype_val)
    B w₀ (eqs.symm ▸ sw) full (by
      intro i hi z r hstrict a physical
      have cv := whole i s hi z (κ ∘ r) (hκ.comp hstrict) a physical
      exact ⟨cv.1,cv.2.2⟩) f sf cf k θ
  change |(∫ x, f x ∂(T.kernel s t hst.le ((K j.val).lim.slice t' q)).comap (e s)) *
    (∫ z, Real.cos (k*z-θ) ∂gaussianReal (v' q) (2 * Real.toNNReal ((t : ℝ)-s))) -
    ∫ x, f x * Real.cos (k*w₀ (e s x)-θ)
      ∂(T.kernel s t hst.le ((K j.val).lim.slice t' q)).comap (e s)| ≤
    (2 * |k| * ((t : ℝ)-s)) * ∫ x, |(g' s).inner x (gradientFun (g' s) (w₀ ∘ e s) x)
      (gradientFun (g' s) f x)| ∂(T.kernel s t hst.le ((K j.val).lim.slice t' q)).comap (e s)
    at atPole
  have eqw (x : V s) : w₀ (e s x) = w s x := coord s x
  simpa only [hit,eqt,eqw,eqs,μ,law] using atPole

end RicciFlow.VolumeDichotomy
