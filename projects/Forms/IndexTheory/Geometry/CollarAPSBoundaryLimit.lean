import IndexTheory.Geometry.CollarAPSTrace

/-!
# Interior collar modes tend to the continuous APS boundary trace

A continuous Whitney section on a closed collar has mode coefficients converging to the
boundary functional. The same section and the same collar map occur at interior and boundary
points; no boundary regularity of its Dirac derivative is assumed.
-/

noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction Manifold ContDiff

namespace IndexTheory.Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  (h : SmoothRiemannianMetric (𝓡 3) Y)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)

local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : SecondCountableTopology Y :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
private local instance : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  exact CompactSpace.isFiniteMeasure

/-- The mode coefficient obtained by extracting the tangential Whitney data at collar time `t`. -/
def whitneySliceMode (ξ : FormsY) (u : M → Whitney.FormFibre4 WM.n) (t : ℝ) : ℝ :=
  ∫ y, WY.pairCovec h (ξ.1, ξ.2.2.1) y (extrEven WY WM c (y, t) (u (c (y, t)))) +
    WY.oddPairCovec h (ξ.2.1, ξ.2.2.2) y (extrOdd WY WM c (y, t) (u (c (y, t))))
    ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Continuous Whitney sections have continuous collar-mode coefficients on every time set
whose full collar slices lie in the section's domain and in the collar chart. -/
theorem continuousOn_whitneySliceMode (ξ : FormsY) {K : Set M} {J : Set ℝ}
    {u : M → Whitney.FormFibre4 WM.n} (hu : ContinuousOn u K)
    (hsource : ∀ y t, t ∈ J → (y, t) ∈ c.source)
    (hK : ∀ y t, t ∈ J → c (y, t) ∈ K) :
    ContinuousOn (whitneySliceMode WY WM h c ξ u) J := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : Continuous fun q : J × Y => (q.2, (q.1 : ℝ)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous fun q : J × Y => c (q.2, (q.1 : ℝ)) :=
    c.contMDiffOn.continuousOn.comp_continuous hp (fun q => hsource q.2 q.1 q.1.property)
  have huc : Continuous fun q : J × Y => u (c (q.2, (q.1 : ℝ))) :=
    hu.comp_continuous hc (fun q => hK q.2 q.1 q.1.property)
  have he : Continuous fun q : J × Y => extrEven WY WM c (q.2, (q.1 : ℝ)) :=
    (continuousOn_extrEven WY WM c c.open_source c.contMDiffOn).comp_continuous hp
      (fun q => hsource q.2 q.1 q.1.property)
  have ho : Continuous fun q : J × Y => extrOdd WY WM c (q.2, (q.1 : ℝ)) :=
    (continuousOn_extrOdd WY WM c c.open_source c.contMDiffOn).comp_continuous hp
      (fun q => hsource q.2 q.1 q.1.property)
  have hg : Continuous fun q : J × Y =>
      WY.pairCovec h (ξ.1, ξ.2.2.1) q.2 (extrEven WY WM c (q.2, (q.1 : ℝ))
        (u (c (q.2, (q.1 : ℝ))))) +
      WY.oddPairCovec h (ξ.2.1, ξ.2.2.2) q.2 (extrOdd WY WM c (q.2, (q.1 : ℝ))
        (u (c (q.2, (q.1 : ℝ))))) :=
    (((WY.continuous_pairCovec h _).comp continuous_snd).clm_apply (he.clm_apply huc)).add
      (((WY.continuous_oddPairCovec h _).comp continuous_snd).clm_apply (ho.clm_apply huc))
  let G : C(J × Y, ℝ) := ⟨_, hg⟩
  let Gc : C(J, C(Y, ℝ)) := ContinuousMap.curry G
  have hi := MeasureTheory.continuous_integral.comp
    ((ContinuousMap.toLp (E := ℝ) 1 (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) ℝ).continuous.comp
      Gc.continuous)
  apply hi.congr
  intro t
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℝ) (p := 1)
    (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) (𝕜 := ℝ) (Gc t))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Mode coefficients from the interior converge to the actual continuous boundary functional.
The raw section `u` and the bounded section `v` are tied by their equality throughout `K`. -/
theorem tendsto_whitneySliceMode_boundaryMode (ξ : FormsY) {K : Set M}
    {u : M → Whitney.FormFibre4 WM.n} (hu : ContinuousOn u K)
    (v : K →ᵇ Whitney.FormFibre4 WM.n) (huv : ∀ x : K, u x = v x)
    {a : ℝ} (ha : a < 0)
    (hsource : ∀ y t, t ∈ Icc a 0 → (y, t) ∈ c.source)
    (hK : ∀ y t, t ∈ Icc a 0 → c (y, t) ∈ K) :
    Tendsto (whitneySliceMode WY WM h c ξ u) (𝓝[<] 0)
      (𝓝 (boundaryMode WY WM h c (fun y => hsource y 0 ⟨ha.le, le_rfl⟩) K
        (fun y => hK y 0 ⟨ha.le, le_rfl⟩) ξ v)) := by
  have hc := continuousOn_whitneySliceMode WY WM h c ξ hu hsource hK
  have hn : Icc a (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have ht := (hc 0 ⟨ha.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem hn)
  have heq : whitneySliceMode WY WM h c ξ u 0 =
      boundaryMode WY WM h c (fun y => hsource y 0 ⟨ha.le, le_rfl⟩) K
        (fun y => hK y 0 ⟨ha.le, le_rfl⟩) ξ v := by
    rw [whitneySliceMode, boundaryMode_apply]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    have he := huv ⟨c (y, 0), hK y 0 ⟨ha.le, le_rfl⟩⟩
    change u (c (y, 0)) = _ at he
    rw [he]
  rwa [heq] at ht

end IndexTheory.Collar
