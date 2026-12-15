import Espacios
import Programa
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Transferencia condicional a la relación de partición

El argumento escrito acerca de los juegos debe producir un programa local
sobre el espacio normalizado. Este archivo comprueba la reducción al enunciado
de grafos con esa hipótesis explícita. No se asume ninguna propiedad del
color de las parejas en un conjunto infinito de tipo completo.
-/

noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Particion592.Modelos
open Particion592.Rangos (Programa Alta Copia Tarea)
variable {a b c d : Ord}

def Local (a b c : Ord) (E : Espacio (a+b+c)) : Prop :=
  ∀ G : E.V → E.V → Prop, (∀ {x y}, G x y → G y x) →
    (∀ x y z, G x y → G x z → G y z → False) →
    (∀ x y, E.r x y → E.escala.nombre x = E.escala.nombre y → ¬G x y) →
     ∃ (P : Type 1) (F : Programa P E.V E.r (fun x y => ¬G x y)),
       F.pendientes F.raiz = Tarea.trabajo a b c

private theorem suficientes {E : Espacio (a+b+c)} (h : Local a b c E)
    (ha : a=1 ∨ ω^a=a) (hb : b=1 ∨ ω^b=b) (hc : c=1 ∨ ω^c=c)
    (num : (a+b+c).card ≤ ℵ₀)
    {G : E.V → E.V → Prop} (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (norm : ∀ x y, E.r x y → E.escala.nombre x = E.escala.nombre y → ¬G x y) :
    ∃ S : Set E.V, Alta E.r (ω^(a+b+c)) S ∧
      ∀ x ∈ S, ∀ y ∈ S, E.r x y → ¬G x y := by
  obtain ⟨_,F,ini⟩ := h G sim tri norm
  have g : F.familia.grado F.familia.raiz = ω^(a+b+c) := by
    change Tarea.suma (F.pendientes F.raiz) = _
    rw [ini,Tarea.trabajo_suma ha hb hc]
  obtain ⟨e,he⟩ := enumeracion (potencia_numerable num)
  have hn : ∀ i < F.familia.grado F.familia.raiz, ∃ n, e n=i := by rwa [g]
  obtain ⟨S,_,t,r⟩ := F.familia.familia_roja e hn
  rw [g] at t
  exact ⟨S,t,r⟩

theorem entera (β : Ord) :
    Copia (· < ·) (univ : Set (ω^β).ToType) (ω^β) := by
  classical
  let g := fun i => if hi : i < ω^β then Ordinal.ToType.mk ⟨i,hi⟩
          else Ordinal.ToType.mk ⟨0,opow_pos β omega0_pos⟩
  refine ⟨g,fun _ _ => trivial,?_⟩
  intro i j lt hj
  dsimp [g]
  rw [dite_eq_left (lt.trans hj),dite_eq_left hj]
  exact Ordinal.ToType.mk.lt_iff_lt.mpr lt

theorem tipo_alto {β : Ord} (S : Set (ω^β).ToType)
    (hS : Alta (· < ·) β S) : typeLT S = ω^β := by
  classical
  apply le_antisymm ((type_set_le S).trans (type_toType _).le)
  let f := fun x => if h : x ∈ S then typein (α:=S) (· < ·) ⟨x,h⟩ else 0
  have e (x) (hx : x ∈ S) : f x = typein (α:=S) (· < ·) ⟨x,hx⟩ := by
    dsimp [f];rw [dite_eq_left hx]
  apply hS.cota f
  · intro x hx;rw [e x hx];exact typein_lt_type _ _
  intro x hx y hy h
  rw [e x hx,e y hy]
  exact (typein_lt_typein _).mpr h

theorem terna {Y : Type} (G : SimpleGraph Y) {x y z : Y}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    ∃ S : Set Y, G.IsClique S ∧ #S=3 := by
  refine ⟨{x,y,z},?_,?_⟩
  · rw [SimpleGraph.isClique_insert, SimpleGraph.isClique_pair]
    refine ⟨fun _ => yz,?_⟩
    intro w hw _
    rcases Set.mem_insert_iff.mp hw with rfl|e
    · exact xy
    rw [Set.mem_singleton_iff] at e
    exact e.symm ▸ xz
  rw [Cardinal.mk_insert (show x ∉ ({y,z}:Set Y) by simp [xy.ne,xz.ne]),
      Cardinal.mk_insert (show y ∉ ({z}:Set Y) by simp [yz.ne]),mk_singleton]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : Cardinal.{0})) (show (1:ℕ)+1+1=3 by rfl)

def Particion (α : Ord) : Prop :=
  ∀ R B : SimpleGraph α.ToType, IsCompl R B →
    (∃ S : Set α.ToType, R.IsClique S ∧ typeLT S = α) ∨
    ∃ S : Set α.ToType, B.IsClique S ∧ #S = 3

theorem de_programa {E : Espacio (a+b+c)} (h : Local a b c E)
    (ha : a=1 ∨ ω^a=a) (hb : b=1 ∨ ω^b=b) (hc : c=1 ∨ ω^c=c)
    (num : (a+b+c).card ≤ ℵ₀) : Particion (ω^(ω^(a+b+c))) := by
  intro R B compl
  classical
  by_cases q : ∃ S, B.IsClique S ∧ #S=3
  · exact Or.inr q
  left
  have tri : ∀ x y z, B.Adj x y → B.Adj x z → B.Adj y z → False :=
    fun _ _ _ i j k => q (terna B i j k)
  obtain ⟨f,_,ord⟩ :=
    E.colorear num (fun h => h.symm) tri _ (entera _)
  let G : E.V → E.V → Prop := fun x y => B.Adj (f x) (f y)
  obtain ⟨S,alt,az⟩ := suficientes h ha hb hc num (G:=G) (fun t => t.symm)
    (fun _ _ _ => tri _ _ _) (fun x y t => (ord x y t).2)
  refine ⟨f '' S,?_,tipo_alto _ (alt.imagen f (fun x _ y _ t => (ord x y t).1))⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  have ng : ¬B.Adj (f x) (f y) := by
    rcases E.total x y with e|l|l
    · exact (ne (congrArg f e)).elim
    · exact az x hx y hy l
    exact fun k => az y hy x hx l k.symm
  rw [← compl.symm.compl_eq]
  exact (SimpleGraph.compl_adj B _ _).mpr ⟨ne,ng⟩

theorem condicional {x : Operacion a} {y : Operacion b} {z : Operacion c}
    {n : ℕ} (h : Local a b c (triple x y z n)) (num : (ω^(a+b+c)).card ≤ ℵ₀) :
    Particion (ω^(ω^(a+b+c))) := by
  have adm : ∀ {d}, Operacion d → d=1 ∨ ω^d=d := by
    intro d op
    cases op with
    | uno => exact .inl rfl
    | grande _ e => exact .inr e
  exact de_programa h (adm x) (adm y) (adm z)
    ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)

end Particion592.Modelos
#print Particion592.Modelos.Local
#check Particion592.Modelos.condicional
#print axioms Particion592.Modelos.condicional
