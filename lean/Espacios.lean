import Numeracion
import Tuplas

/-!
# El espacio de partida y su ultrafiltro de referencia

El índice n de la torre es uno menos que el grado inicial K. El mismo
valor de n sirve para cualquier número épsilon numerable. Los ordinales
de esta construcción viven en el universo 0.
-/

noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos

def Compara {Z : Type} (r : Z → Z → Prop) : Prop :=
  ∀ x y, x=y ∨ r x y ∨ r y x

theorem Compara.lex {Z : Type} {r : Z → Z → Prop} (h : Compara r) :
    Compara (List.Lex r) := by
  intro x
  induction x with
  | nil =>
    intro y
    cases y with
    | nil => exact .inl rfl
    | cons => exact .inr (.inl .nil)
  | cons x xs ih =>
    intro y
    cases y with
    | nil => exact .inr (.inr .nil)
    | cons y ys =>
      rcases h x y with a|a|a
      · subst y
        rcases ih ys with g|g|g
        · exact .inl (congrArg _ g)
        · exact .inr (.inl (.cons g))
        exact .inr (.inr (.cons g))
      · exact .inr (.inl (.rel a))
      exact .inr (.inr (.rel a))

theorem Compara.por_longitud {Z : Type} {r : Z → Z → Prop} (h : Compara r) :
    Compara (Modelos.por_longitud r) := by
  intro x y
  rcases lt_trichotomy x.length y.length with g|g|g
  · exact .inr (.inl (.inl g))
  · rcases h.lex x y with a|a|a
    · exact .inl a
    · exact .inr (.inl (.inr ⟨g,a⟩))
    exact .inr (.inr (.inr ⟨g.symm,a⟩))
  exact .inr (.inr (.inl g))

theorem Compara.por_cabecera {Z : Type} {r : Z → Z → Prop} (h : Compara r) :
    Compara (Escalera.antes r) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  rcases lt_trichotomy i j with t|t|t
  · exact .inr (.inl (.inl t))
  · subst j
    rcases h x y with a|a|a
    · subst y;exact .inl rfl
    · exact .inr (.inl (.inr ⟨rfl,a⟩))
    exact .inr (.inr (.inr ⟨rfl,a⟩))
  exact .inr (.inr (.inl t))

theorem Compara.listas {Z : Type} {r : Z → Z → Prop} (h : Compara r)
    {a : Ord} (D : Escalera a) : Compara (D.compara r) := by
  intro x y
  rcases h.por_cabecera.lex x.val y.val with eq|u
  · exact .inl (Subtype.ext eq)
  exact .inr u

/-- Orden de hijos ya construido. -/
structure Hijos (d : Ord) where
  B : Type
  r : B → B → Prop
  total : Compara r
  medida : Medida B r (ω^d)
  referencia : Ultrafilter B

/-- A partir de la primera operación se dispone de bloques separados
por el primer parámetro. La medida de los hijos de cada bloque puede
ser diferente. -/
structure Espacio (d : Ord) where
  V : Type
  r : V → V → Prop
  total : Compara r
  escala : Escala V r d
  referencia : Ultrafilter V
  umbral : ∀ k : ℕ, ∀ᶠ x in referencia, k < escala.nombre x

variable {d a b c : Ord}

def semillas : Ultrafilter ℕ := Ultrafilter.of atTop

theorem libre : semillas.toFilter ≤ atTop := Ultrafilter.of_le _

def baseNatural : Hijos 0 := ⟨ℕ,(· < ·),by
  intro x y
  rcases lt_trichotomy x y with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h),natural,semillas⟩

def Espacio.hijos (E : Espacio d) : Hijos d :=
  ⟨E.V,E.r,E.total,E.escala.medida,E.referencia⟩

theorem Hijos.noVacio (H : Hijos d) : Nonempty H.B := by
  obtain ⟨x,_⟩ := Ultrafilter.nonempty_of_mem
    (show (univ : Set H.B) ∈ H.referencia from univ_mem)
  exact ⟨x⟩

theorem longitud (H : Hijos d) (n : ℕ) :
    ∀ᶠ l : List H.B in Tuplas.serie H.referencia n, l.length=n := by
  induction n with
  | zero => rw [Tuplas.serie];exact rfl
  | succ n ih =>
    rw [Tuplas.siguiente]
    apply Eventually.of_forall
    intro v
    filter_upwards [ih] with l h
    simp [h]

def Hijos.naturales (H : Hijos d) : Espacio (d+1) where
  V := List H.B
  r := por_longitud H.r
  total := H.total.por_longitud
  escala := ordinaria H.medida
  referencia := semillas.bind fun n => Tuplas.serie H.referencia (n+1)
  umbral := by
    intro k
    change ∀ᶠ n : ℕ in semillas, ∀ᶠ l : List H.B in Tuplas.serie H.referencia (n+1), k<l.length
    have grande : ∀ᶠ n in semillas, k < n := (eventually_gt_atTop k).filter_mono libre
    filter_upwards [grande] with n hn
    filter_upwards [longitud H (n+1)] with l h
    omega

def Hijos.arbol (H : Hijos d) (D : Escalera a) :=
  arbolListas (B:=H.B) a D.cofinal

def Hijos.nivel (H : Hijos d) (D : Escalera a) (n : ℕ) :=
  torre (H.arbol D) H.referencia n

/-- Se conserva tanto la proyección a los prefijos físicos como la
capacidad inicial. -/
def Hijos.inicial (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    Ultrafilter (H.nivel D n).X :=
  (torreDeListas h D.cofinal H.referencia n).choose

theorem Hijos.inicial_spec (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    (H.inicial D h n).toFilter ≤ Filter.comap (H.nivel D n).pos (cono D.f a []) ∧
    Cap H.referencia.toFilter (H.nivel D n).prior a (H.inicial D h n) :=
  (torreDeListas h D.cofinal H.referencia n).choose_spec

def Hijos.valores (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    Ultrafilter (Sitio H.B D.f a) :=
  (H.inicial D h n).map (H.nivel D n).pos

theorem Hijos.valores_spec (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    (H.valores D h n).toFilter ≤ cono D.f a [] := by
  rw [valores,Ultrafilter.coe_map,map_le_iff_le_comap]
  exact (H.inicial_spec D h n).1

def Hijos.transfinitos (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    Espacio (d+a) := by
  letI := H.noVacio
  exact {
    V := D.Lista H.B
    r := D.compara H.r
    total := H.total.listas D
    escala := D.epsilon h H.medida
    referencia := (H.valores D h n).map D.fin
    umbral := by
      intro k
      filter_upwards [D.referencia [] _ (H.valores_spec D h n) k] with w hw
      obtain ⟨m,v,t,gt,p⟩ := hw
      change k < Escalera.cabecera w.val
      rw [p,List.nil_append,Escalera.cabecera]
      exact gt
  }

inductive Operacion : Ord → Type 1 where
  | uno : Operacion 1
  | grande {a : Ord} (D : Escalera a) (fijo : ω^a=a) : Operacion a

theorem enumeracion (h : d.card ≤ ℵ₀) : ∃ e : ℕ → Ord, ∀ i < d, ∃ n, e n=i := by
  classical
  have t : #d.ToType ≤ #ℕ := by simpa using h
  obtain ⟨f⟩ := t
  let g := fun i => if s : ∃ z, f z=i then (Ordinal.ToType.mk.symm s.choose).val else 0
  refine ⟨g,?_⟩
  intro i hi
  let z : d.ToType := Ordinal.ToType.mk ⟨i,hi⟩
  have s : ∃ w, f w=f z := ⟨z,rfl⟩
  refine ⟨f z,?_⟩
  unfold g
  rw [dite_eq_left s,f.injective s.choose_spec]
  simp [z]

theorem operacion (num : a.card ≤ ℵ₀) (h : a=1 ∨ ω^a=a) : Nonempty (Operacion a) := by
  rcases h with rfl | ha
  · exact ⟨.uno⟩
  obtain ⟨D⟩ := Escalera.existe (enumeracion num)
  exact ⟨.grande D ha⟩

def Hijos.elevar (H : Hijos d) (op : Operacion a) (n : ℕ) : Espacio (d+a) :=
  match op with
  | .uno => H.naturales
  | .grande D h => H.transfinitos D h n

def triple (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    Espacio (a+b+c) := by
  let e := baseNatural.elevar x n
  let f := e.hijos.elevar y n
  have eq : (0+a+b+c) = a+b+c := by rw [zero_add]
  exact eq ▸ f.hijos.elevar z n

theorem Espacio.colorear (E : Espacio d) (num : d.card ≤ ℵ₀)
    {Y : Type} {s G : Y → Y → Prop}
    (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (S : Set Y) (c : Rangos.Copia s S (ω^(ω^d))) :
    ∃ f : E.V → Y, (∀ x, f x ∈ S) ∧
      ∀ x y, E.r x y → s (f x) (f y) ∧
        (E.escala.nombre x = E.escala.nombre y → ¬G (f x) (f y)) :=
  E.escala.normalizada num sim tri S c

end Particion592.Modelos
#print axioms Particion592.Modelos.Hijos.inicial_spec
#print axioms Particion592.Modelos.triple
#print axioms Particion592.Modelos.Espacio.colorear
