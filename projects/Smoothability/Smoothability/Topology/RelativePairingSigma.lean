/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeHomologySigma
public import Smoothability.Topology.ModuleCohomologySigma
public import Smoothability.Topology.RelativePairingNaturality
public import Smoothability.LinearAlgebra.BilinearForm.FiniteSums

/-! # Orthogonal splitting of the actual relative pairing on finite disjoint unions -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability

variable (K : Type) [Field K] {ι : Type} [Fintype ι] (P : ι → TopPair.{0})
variable [∀ i, Subsingleton (singularModuleCohomology K 1 (P i).snd)]
  [∀ i, Subsingleton (singularModuleCohomology K 2 (P i).snd)]

instance pairSigmaCohomologyOne_subsingleton :
    Subsingleton (singularModuleCohomology K 1 (TopPair.sigma P).snd) :=
  (singularModuleCohomologySigmaEquiv K 1 (fun i => (P i).snd)).injective.subsingleton

instance pairSigmaCohomologyTwo_subsingleton :
    Subsingleton (singularModuleCohomology K 2 (TopPair.sigma P).snd) :=
  (singularModuleCohomologySigmaEquiv K 2 (fun i => (P i).snd)).injective.subsingleton

/-- Every relative intersection value is the sum of its original component values. -/
theorem relativeIntersectionForm_sigma
    (c : relativeModuleHomology K (TopPair.sigma P) 4)
    (a b : singularModuleCohomology K 2 (TopPair.sigma P).fst) :
    relativeIntersectionForm K (TopPair.sigma P) c a b =
      ∑ i, relativeIntersectionForm K (P i)
        (relativeModuleHomologySigmaProjection K 4 P c i)
        (singularModuleCohomologyMap K 2
          (ContinuousMap.sigmaMk (X := fun j => (P j).fst) i) a)
        (singularModuleCohomologyMap K 2
          (ContinuousMap.sigmaMk (X := fun j => (P j).fst) i) b) := by
  let ci := relativeModuleHomologySigmaProjection K 4 P c
  have hc : ∑ i, TopPair.singularHomologyMap (TopPair.sigmaι P i)
      (ModuleCat.of K K) 4 (ci i) = c :=
    (relativeModuleHomologySigmaSum_apply K 4 P ci).symm.trans
      (relativeModuleHomologySigmaSum_projection K 4 P c)
  calc
    relativeIntersectionForm K (TopPair.sigma P) c a b =
        relativeIntersectionForm K (TopPair.sigma P)
          (∑ i, TopPair.singularHomologyMap (TopPair.sigmaι P i)
            (ModuleCat.of K K) 4 (ci i)) a b := congrArg
              (fun z => relativeIntersectionForm K (TopPair.sigma P) z a b) hc.symm
    _ = ∑ i, relativeIntersectionForm K (TopPair.sigma P)
        (TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of K K) 4 (ci i)) a b := by
      simp only [relativeIntersectionForm_apply, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (relativeIntersectionForm_naturality K (P i) (TopPair.sigmaι P i) (ci i) a b).symm

/-- Actual summand restrictions give the orthogonal isometry, using the original relative
class's components and no independently supplied block-pairing hypothesis. -/
@[expose] def relativeIntersectionSigmaIsometry
    (c : relativeModuleHomology K (TopPair.sigma P) 4) :
    (relativeIntersectionForm K (TopPair.sigma P) c).IsometryEquiv
      (LinearMap.BilinForm.pi (fun i => relativeIntersectionForm K (P i)
        (relativeModuleHomologySigmaProjection K 4 P c i))) where
  toLinearEquiv := singularModuleCohomologySigmaEquiv K 2 (fun i => (P i).fst)
  map_app' a b := by
    rw [LinearMap.BilinForm.pi_apply]
    exact (relativeIntersectionForm_sigma K P c a b).symm

end Smoothability
