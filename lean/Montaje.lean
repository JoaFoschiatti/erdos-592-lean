import Papeles
import Intercambio

/-!
# Criterio de tres palabras con un solo encuentro por vértice

Se aplica la formalización de los turnos adaptativos. En cada papel
se admite una familia de longitudes sin cota. El intercambio solo usa
el orden de las marcas y las terminaciones.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Espina
open Proceso Reflejo Prefijos

structure Puesto where
  iz : Papel
  de : Papel
  fin : Senal

def Puesto.bien (t : Puesto) (i : Actor) :=
  t.fin.evento.actor=i ∧ t.fin.evento.finaliza=true ∧
  Orientados i (izq i) (der i) t.iz t.de ∧
  ∀ s ∈ t.iz.region ∪ t.de.region, s.tiempo<t.fin.tiempo

abbrev Condicion := Lista → Lista → Prop

structure Montaje where
  a : Puesto
  b : Puesto
  c : Puesto
  ab : Condicion
  ac : Condicion
  bc : Condicion

def ParValido (x y : Forma) (U V : Papel) (a b : Senal) (r : Condicion) :=
  ∃ l, U.lee x l ∧ ∃ t, V.lee y t ∧ r (l++[a]) (t++[b])

def Montaje.admite (t : Montaje) (x y : Forma) :=
  ParValido x y t.a.iz t.b.iz t.a.fin t.b.fin t.ab ∧
  ParValido x y t.a.de t.c.iz t.a.fin t.c.fin t.ac ∧
  ParValido x y t.b.de t.c.de t.b.fin t.c.fin t.bc

def Montaje.intercambia (t : Montaje) :=
  ∀ x y z w u v, t.ab x z → t.ac y u → t.bc w v →
    ∃ q, Prefijos.total Prefijos.inicial q ∧ ver 0 q=juntos x y ∧ ver 1 q=juntos z w ∧ ver 2 q=juntos u v

def Montaje.valido (t : Montaje) :=
  t.a.bien 0 ∧ t.b.bien 1 ∧ t.c.bien 2 ∧ t.intercambia

def Montaje.puesto (t : Montaje) (i : Actor) := if i=0 then t.a else if i=1 then t.b else t.c

def Montaje.cond (t : Montaje) (i j : Actor) :=
  if i=0 then (if j=1 then t.ab else t.ac) else t.bc

variable {A B : Base} {a b : Ord} {T : Montaje}
  {L : Completo ordenar A peso a} {R : Completo A B tam b}

def Puesto.par (z : Puesto) (L : Completo ordenar A peso a) (R : Completo A B tam b) :=
  ((montar L R z.iz).juego.leer (.termina z.fin),(montar L R z.de).juego.leer (.termina z.fin))

theorem Puesto.acopla {z : Puesto} {i : Actor} (h : z.bien i)
    (L : Completo ordenar A peso a) (R : Completo A B tam b) :
    Acopla i (izq i) (der i) (z.par L R).1 (z.par L R).2 := by
  apply (juntar_raiz L R h.2.2.1).fin h.1 h.2.1
  rw [zona_montar,zona_montar]
  exact h.2.2.2

variable {X : Type} {G : X → X → Prop}

def Montaje.reglas (t : Montaje) (G : X → X → Prop) : Reglas X :=
  fun i j l r x y => G x y ∧ if i<j then t.cond i j l r else t.cond j i r l

theorem Montaje.simetrica (t : Montaje) (g : ∀ {x y}, G x y → G y x) :
    Simetria (t.reglas G) := by
  intro i j ne
  funext l r x y
  apply propext
  have e : G x y ↔ G y x := ⟨g,g⟩
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [reglas,invertir,h,not_lt_of_ge h.le,↓reduceIte,e]
  simp only [reglas,invertir,h,not_lt_of_ge h.le,↓reduceIte,e]

theorem Montaje.mezcla (h : T.intercambia) (G : X → X → Prop) : Mezcla (T.reglas G) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ x y z => h _ _ _ _ _ _ x.2 y.2 z.2

def condicion (G : X → X → Prop) (t : Montaje) : Meta (X × Forma) (X × Forma) :=
  fun _ _ x y => G x.1 y.1 ∧ t.admite x.2 y.2

theorem por_par {G : B.V → B.V → Prop} (e : Duelo (condicion G T) (raiz L R) (raiz L R))
    (i j : Actor) (l : i<j) (x y : Papel) (r s : Senal)
    (q : ∀ m n, T.admite m n → ParValido m n x y r s (T.cond i j)) :
    Favorable (T.reglas G i j) (.abierta [] ((montar L R x).juego.leer (.termina r)))
      (.abierta [] ((montar L R y).juego.leer (.termina s))) := by
  apply (evaluacion (T.reglas G i j) r s
    (.abierta [] (montar L R x).juego) (.abierta [] (montar L R y).juego)).mp
  apply Proyecta.duelo (proyectar_raiz L R x) (proyectar_raiz L R y) x.pocas y.pocas
  refine vence_mono ?_ e
  rintro _ _ m n ⟨h,t⟩
  obtain ⟨u,hx,v,hy,k⟩ := q _ _ t
  exact ⟨u,hx,v,hy,h,by rw [ite_eq_left l];exact k⟩

theorem por_montaje {G : B.V → B.V → Prop} (s : ∀ {x y}, G x y → G y x)
    (h : T.valido) (e : Duelo (condicion G T) (raiz L R) (raiz L R)) :
    ∃ x y z, G x y ∧ G x z ∧ G y z := by
  apply tres_partidas (fun i => (T.puesto i).par L R) _ (T.simetrica s)
    (Montaje.mezcla h.2.2.2 G) (fun _ _ _ _ _ _ _ t => t.1)
  · exact por_par e 0 1 (by decide) _ _ T.a.fin T.b.fin (fun _ _ z => z.1)
  · exact por_par e 0 2 (by decide) _ _ T.a.fin T.c.fin (fun _ _ z => z.2.1)
  · exact por_par e 1 2 (by decide) _ _ T.b.fin T.c.fin (fun _ _ z => z.2.2)
  intro i
  apply Puesto.acopla
  rcases Prefijos.tres i with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  exact h.2.2.1

def Bastan {I : Type} (l : I → Montaje) :=
  (∀ j, (l j).valido) ∧ ∀ x y : Forma, cantidad (total x) (total y) → ∃ j, (l j).admite x y

theorem no_azul {I : Type} [Finite I] {l : I → Montaje}
    (z : Bastan l) (L : Completo ordenar A peso a) (R : Completo A B tam b)
    (G : B.V → B.V → Prop) (s : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ¬Duelo (color G) (Aux.olvida (raiz L R)) (Aux.olvida (raiz L R)) := by
  intro e
  have c : Cuenta (raiz L R) total := (normal_raiz L R).cuenta
  have u : Duelo (fun v w x y => ∃ j, condicion G (l j) v w x y) (raiz L R) (raiz L R) := by
    refine convertir ?_ (registrar _ _ e)
    intro x y i j _ _ hx hy k g
    obtain ⟨m,f⟩ := z.2 x.2 y.2 (by rw [c x _ hx,c y _ hy];exact k)
    exact ⟨m,g,f⟩
  obtain ⟨j,h⟩ := fijar_tipo (G:=fun j => condicion G (l j)) _ _ u
  obtain ⟨x,y,v,r,g,q⟩ := por_montaje s (z.1 j) h
  exact tri x y v r g q

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.no_azul
