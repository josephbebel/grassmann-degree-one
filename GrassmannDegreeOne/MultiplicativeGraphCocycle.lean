import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Multiplicative edge cocycles and vertex normalizations -/

namespace GrassmannDegreeOne

namespace SimpleGraph

universe uV uA

variable {V : Type uV} {A : Type uA} [CommGroup A]
variable (G : _root_.SimpleGraph V)

/-- Oriented multiplicative data on graph edges. -/
structure EdgeRatios (A : Type uA) [CommGroup A] where
  ratio : ∀ ⦃u v : V⦄, G.Adj u v → A

namespace EdgeRatios

/-- Product of the oriented ratios along a walk. -/
def walkProduct (C : EdgeRatios G A) {u v : V} (p : G.Walk u v) : A :=
  p.concatRec (Hnil := 1) fun _ h a => a * C.ratio h

@[simp]
theorem walkProduct_nil (C : EdgeRatios G A) (u : V) :
    C.walkProduct (G := G) (_root_.SimpleGraph.Walk.nil : G.Walk u u) = 1 := rfl

@[simp]
theorem walkProduct_concat (C : EdgeRatios G A) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    walkProduct (G := G) C (p.concat h) =
      walkProduct (G := G) C p * C.ratio h := by
  simp [walkProduct]

/-- Cycle-product-one in the form directly needed for normalization: the
product depends only on the endpoints, not on the chosen walk.  A
triangle/square generation theorem can discharge this field by reducing two
walks to elementary cycles. -/
def CycleProductOne (C : EdgeRatios G A) : Prop :=
  ∀ ⦃u v : V⦄ (p q : G.Walk u v),
    walkProduct (G := G) C p = walkProduct (G := G) C q

/-- Path-independent edge ratios are a coboundary: they come from one vertex
scale on every vertex of a preconnected graph. -/
noncomputable def vertexScaleOfCycleProductOne
    [Nonempty V] (C : EdgeRatios G A) (hconn : G.Preconnected)
    : V → A := by
  classical
  let root : V := Classical.choice inferInstance
  exact fun v => walkProduct (G := G) C (Classical.choice (hconn root v))

theorem vertexScaleOfCycleProductOne_mul_ratio
    [Nonempty V] (C : EdgeRatios G A) (hconn : G.Preconnected)
    (hcycle : CycleProductOne (G := G) C) {u v : V} (h : G.Adj u v) :
    vertexScaleOfCycleProductOne G C hconn u * C.ratio h =
      vertexScaleOfCycleProductOne G C hconn v := by
  classical
  let root : V := Classical.choice inferInstance
  let p : G.Walk root u := Classical.choice (hconn root u)
  let q : G.Walk root v := Classical.choice (hconn root v)
  change walkProduct (G := G) C p * C.ratio h = walkProduct (G := G) C q
  rw [← walkProduct_concat (G := G) C p h]
  exact hcycle (p.concat h) q

end EdgeRatios

end SimpleGraph

end GrassmannDegreeOne
