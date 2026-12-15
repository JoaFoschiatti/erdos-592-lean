import Aplanar

/-!
# Un bloque central con dos bandas privadas

Se mecaniza la descripción del paso en que una vista tiene tantos
hijos como pida, mientras que la otra pasa por uno solo. Las longitudes
a ambos lados del centro se pueden decidir en la vista correspondiente.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

structure Ventana where
  pre : Banda
  pos : Banda
  fpre : pre.Finite
  fpos : pos.Finite

def Ventana.con (s : Ventana) (m : Banda) := marco s.pre m s.pos
def Ventana.centro (s : Ventana) {M : Type} (u : M → ℕ) (P : Adorno M) :=
  Centro u s.pre P s.pos

def Enmarca (i a b : Actor) (s : Ventana) (m : Banda) :=
  Exclusiva i a b s.pre ∧ Exclusiva i a b s.pos ∧ Precede s.pre m ∧ Precede m s.pos

theorem Ventana.finita (s : Ventana) {v : Banda} (u : v.Finite) : (s.con v).Finite :=
  finito_marco s.fpre u s.fpos

variable {A M : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ} {u : M → ℕ}
  {p : Aux A (List M)} {P : Adorno M} {x : Rama A} {s : Ventana}

def celda (p : Aux A (List M)) (s : Ventana) (x : Rama A) (k : Sitio) :=
  if k=0 then tintar s.pre p else if k=1 then x else tintar s.pos p

def marcoFila (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (List M)) (s : Ventana)
    (x : Rama A) : Rama (List A) :=
  ⟨pedidos U μ (celda p s x) centradas,s.con x.zona⟩

theorem giro3 (i : Sitio) : i=0 ∨ i=1 ∨ i=2 := Prefijos.tres i

theorem controlador (e : (Aux.olvida p).transmite μ) (k : Cuenta p (peso_lista u))
    (d : Pocos (s.centro u P)) (q : Proyecta p (s.centro u P) x.juego) :
    Traduce μ (Aux.consigna p some) (esquema u s.pre P s.pos) (celda p s x) := by
  let _ := finite_coe_iff.mpr s.fpre
  let _ := finite_coe_iff.mpr s.fpos
  apply traduce_con e
  · intro i
    rcases giro3 i with rfl|rfl|rfl
    · exact tinta_proyecta (S:=s.pre) k
    · exact q
    exact tinta_proyecta (S:=s.pos) k
  intro i
  rcases giro3 i with rfl|rfl|rfl
  · exact pocos (S:=s.pre) _
  · exact d
  exact pocos (S:=s.pos) _

theorem proyecta_marco (lib : U.toFilter ≤ atTop)
    (e : (Aux.olvida p).transmite μ) (k : Cuenta p (peso_lista u))
    (d : Pocos (s.centro u P)) (q : Proyecta p (s.centro u P) x.juego) :
    Proyecta (multi U μ p) (s.centro u P) (marcoFila U μ p s x).juego := by
  intro W E K w h
  apply (controlador e k d q).naturales lib centradas
  exact Interpreta.mono (Interpreta.consigna h) (fun _ _ a => aplanar a)

theorem avanza_blanca (U : Ultrafilter ℕ) (h : x.valida μ) : (pasa U μ x).valida (padron U μ) := by
  have z : correcta μ [x] := by simp [correcta,h]
  exact ⟨senales_mono (ordinaria_zona _ z) (union_subset Subset.rfl (empty_subset _)),
    ordinaria_transmite _ z⟩

theorem celda_correcta (e : (Aux.olvida p).transmite μ) (s : Ventana) (h : x.valida μ) (i : Sitio) :
    (celda p s x i).valida μ ∧ (celda p s x i).zona ⊆ s.con x.zona := by
  rcases giro3 i with rfl|rfl|rfl
  · exact ⟨tinta_valida _ e,fun _ m => Or.inl (Or.inl m)⟩
  · exact ⟨h,fun _ m => Or.inl (Or.inr m)⟩
  exact ⟨tinta_valida _ e,fun _ m => Or.inr m⟩

theorem fila_buena (e : (Aux.olvida p).transmite μ) (s : Ventana) (h : x.valida μ)
    (l : List Sitio) : correcta μ (l.map (celda p s x)) ∧
      zona (l.map (celda p s x)) ⊆ s.con x.zona := by
  induction l with
  | nil => exact ⟨by simp [correcta],empty_subset _⟩
  | cons i l ih =>
    have q := celda_correcta e s h i
    rw [List.map_cons,correcta_cons,zona_cons]
    exact ⟨⟨q.1,ih.1⟩,q.2,ih.2⟩

theorem marco_valido (U : Ultrafilter ℕ)
    (e : (Aux.olvida p).transmite μ) (s : Ventana) (h : x.valida μ) :
    (marcoFila U μ p s x).valida (padron U μ) := by
  have f := fila_buena e s h
  exact ⟨fun t => senales_mono (ordinaria_zona _ (f t.val).1) (f t.val).2,
    fun _ z t => ordinaria_transmite _ (f t.val).1 _ z⟩

theorem real_fila (p : Aux A (List M)) (x : Rama A) (s : Ventana) (t : ↥centradas) :
    ∃ a b, t.val.map (celda p s x) = List.replicate a (tintar s.pre p) ++
      x::List.replicate b (tintar s.pos p) := by
  obtain ⟨t,⟨a,b,rfl⟩⟩ := t
  exact ⟨a,b,by rw [List.map_append,List.map_cons,List.map_replicate,List.map_replicate];rfl⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.proyecta_marco
#print axioms Particion592.Interaccion.Espina.marco_valido
