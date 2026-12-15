import Etiquetas
import Tuplas

/-!
# Realización de las etiquetas en una operación ordinaria

A ambas partidas se les comunica un máximo común. Un hijo compartido
recibe un único índice y los hijos privados conservan su orden.
-/
noncomputable section
open Set Filter Particion592.Tuplas
namespace Particion592.Etiquetas

/-- Las tres primeras listas son etiquetas. Las otras tres son las
posiciones físicas que recibirán esos hijos en el mismo orden. -/
inductive Posiciones : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Prop where
  | fin : Posiciones [] [] [] [] [] []
  | izq {a m x y z s t u} : a ∉ y → Posiciones x y z s t u →
      Posiciones (a::x) y (a::z) (m::s) t (m::u)
  | der {a m x y z s t u} : a ∉ x → Posiciones x y z s t u →
      Posiciones x (a::y) (a::z) s (m::t) (m::u)
  | comun {a m x y z s t u} : a ∉ x → a ∉ y → Posiciones x y z s t u →
      Posiciones (a::x) (a::y) (a::z) (m::s) (m::t) (m::u)

variable {x y z : List ℕ}

theorem mascaras (h : Union x y z) :
    ∃ a b : List Bool, a.length=z.length ∧ b.length=z.length ∧
      cupo a=x.length ∧ cupo b=y.length ∧
      ∀ p : List ℕ, p.length=z.length → Posiciones x y z (Particion592.Tuplas.elegir a p) (Particion592.Tuplas.elegir b p) p := by
  induction h with
  | nil =>
    refine ⟨[],[],rfl,rfl,rfl,rfl,?_⟩
    intro p hp
    cases p with
    | nil => exact .fin
    | cons => simp at hp
  | izq e _ ih =>
    obtain ⟨a,b,ha,hb,ca,cb,r⟩ := ih
    refine ⟨true::a,false::b,by simp [ha],by simp [hb],by simp [cupo,ca],cb,?_⟩
    intro p hp
    cases p with
    | nil => simp at hp
    | cons m s => exact .izq e (r s (Nat.succ.inj hp))
  | der e _ ih =>
    obtain ⟨a,b,ha,hb,ca,cb,r⟩ := ih
    refine ⟨false::a,true::b,by simp [ha],by simp [hb],ca,by simp [cupo,cb],?_⟩
    intro p hp
    cases p with
    | nil => simp at hp
    | cons m s => exact .der e (r s (Nat.succ.inj hp))
  | comun e f _ ih =>
    obtain ⟨a,b,ha,hb,ca,cb,r⟩ := ih
    refine ⟨true::a,true::b,by simp [ha],by simp [hb],
      by simp [cupo,ca],by simp [cupo,cb],?_⟩
    intro p hp
    cases p with
    | nil => simp at hp
    | cons m s => exact .comun e f (r s (Nat.succ.inj hp))

variable {U : Ultrafilter ℕ} {A B : Set (List ℕ)} {S : Set ℕ}

theorem responder (lib : U.toFilter ≤ atTop) (N : ℕ) (h : Union x y z)
    (hx : A ∈ serie U (x.length+1)) (hy : B ∈ serie U (y.length+1)) (hz : S ∈ U) :
    ∃ i j p : List ℕ, ∃ M, M ∈ S ∧ (p++[M]).Pairwise (· < ·) ∧
      (∀ a ∈ p++[M], N<a) ∧ Posiciones x y z i j p ∧ i++[M] ∈ A ∧ j++[M] ∈ B := by
  obtain ⟨a,b,ha,hb,ca,cb,r⟩ := mascaras h
  let m := fun u : Bool => if u then b else a
  let C := fun u : Bool => if u then B else A
  have hm (u : Bool) : (m u).length=z.length := by
    cases u
    · exact ha
    · exact hb
  have ha (u : Bool) : C u ∈ serie U (cupo (m u)+1) := by
    cases u
    · simpa only [m,C,Bool.false_eq_true,↓reduceIte,ca] using hx
    · simpa only [m,C,↓reduceIte,cb] using hy
  obtain ⟨p,M,k,u,s,t,l⟩ := simultaneas lib z.length N m hm C ha hz
  exact ⟨_,_,p,M,u,s,t,r p k,l false,l true⟩

theorem peticiones {L : ℕ} {d : Duenos} {r s : Capa L}
    {x y : List (Fin r.n)} {z t : List (Fin s.n)}
    (a : r.observa d false x) (b : r.observa d true y)
    (c : s.observa d false z) (e : s.observa d true t)
    (iz : ∀ i ∈ r.nombra x, i ∈ s.nombra z)
    (der : ∀ i ∈ s.nombra t, i ∈ r.nombra y)
    (lib : U.toFilter ≤ atTop) (N : ℕ)
    (hx : A ∈ serie U (x.length+1)) (ht : B ∈ serie U (t.length+1)) (hz : S ∈ U) :
    ∃ l, Creciente l ∧ ∃ i j p : List ℕ, ∃ M, M ∈ S ∧ (p++[M]).Pairwise (· < ·) ∧
      (∀ a ∈ p++[M], N<a) ∧ Posiciones (r.nombra x) (s.nombra t) l i j p ∧
      i++[M] ∈ A ∧ j++[M] ∈ B := by
  obtain ⟨l,h,cre⟩ := dos_testigos a b c e iz der
  exact ⟨l,cre,responder lib N h (by simpa [Capa.nombra] using hx)
      (by simpa [Capa.nombra] using ht) hz⟩

end Particion592.Etiquetas
#print axioms Particion592.Etiquetas.peticiones
