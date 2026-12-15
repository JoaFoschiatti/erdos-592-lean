import Ensamblar
import Intercambio

/-!
# Reducción a una afirmación exclusivamente sobre árboles finitos

No queda ninguna hipótesis de estrategia, regularidad de la coloración
ni construcción de prefijos. Se pide una ejecución testigo por pareja
de formas finitas y unas cotas uniformes para describir sus casillas.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion
open Proceso Reflejo Prefijos

variable {L n : ℕ} {A : Type} {μ : Ultrafilter A} {p : Aux A Forma}
  {G : A → A → Prop} {F : Molde L n → Rama A} {i j : Actor}

structure Tipo (L n : ℕ) where
  codigo : Corta Clave L
  fin : Actor → Letra L
  moldes : Actor → Actor → Molde L n
  autor : ∀ i, (fin i).val.evento.actor=i
  termina : ∀ i, (fin i).val.evento.finaliza=true
  coincide : ∀ i, sirven L n i (izq i) (der i) (moldes i (izq i)) (moldes i (der i))
  previo : ∀ i j, i≠j → ∀ s ∈ banda L n (moldes i j), s.tiempo < (fin i).val.tiempo

instance : Finite (Tipo L n) := by
  classical
  let _ := finita_corta (G:=Clave) L
  let _ := Fintype.ofFinite (Letra L)
  let _ := Fintype.ofFinite (Molde L n)
  let f := fun v : Tipo L n => (v.codigo,v.fin,v.moldes)
  apply Finite.of_injective f
  intro v w g
  cases v;cases w
  simp only [f,Prod.mk.injEq] at g
  obtain ⟨rfl,rfl,rfl⟩ := g
  rfl

def Tipo.admite (t : Tipo L n) (x y : Forma) :=
  ∃ q : Partes, total inicial (concatenar q) ∧ guia inicial q=t.codigo.val ∧
    ∀ i j : Actor, i≠j → ∃ l, dibuja L n (t.moldes i j) (if i<j then x else y) l ∧
      l++[(t.fin i).val]=lista i j 0 q

def CubreFormas (L n : ℕ) :=
  ∀ x y : Forma, cantidad (hojas x) (hojas y) → ∃ t : Tipo L n, t.admite x y

def Tipo.objetivo (G : A → A → Prop) (t : Tipo L n) : Meta (A × Forma) (A × Forma) :=
  fun _ _ x y => G x.1 y.1 ∧ t.admite x.2 y.2

def Tipo.dialogo (t : Tipo L n) (F : Molde L n → Rama A) (i j : Actor) :=
  (F (t.moldes i j)).juego.leer (.termina (t.fin i).val)

def Tipo.dupla (t : Tipo L n) (F : Molde L n → Rama A) (i : Actor) :=
  (t.dialogo F i (izq i),t.dialogo F i (der i))

theorem Tipo.acopla (t : Tipo L n) (h : Instancia L n μ p F) (i : Actor) :
    Acopla i (izq i) (der i) (t.dupla F i).1 (t.dupla F i).2 := by
  apply (h.junta (t.coincide i)).fin (t.autor i) (t.termina i)
  rw [h.zona,h.zona]
  intro s m
  rcases m with m|m
  · exact t.previo _ _ (vecinos i).1 _ m
  exact t.previo _ _ (vecinos i).2.1 _ m

theorem Tipo.pareja {t : Tipo L n} (h : Instancia L n μ p F)
    (d : Duelo (t.objetivo G) p p) (lt : i<j) :
    Favorable (regla G t.codigo.val i j) (.abierta [] (t.dialogo F i j))
      (.abierta [] (t.dialogo F j i)) := by
  apply (evaluacion (regla G t.codigo.val i j) (t.fin i).val (t.fin j).val
    (.abierta [] (F (t.moldes i j)).juego) (.abierta [] (F (t.moldes j i)).juego)).mp
  apply Proyecta.duelo (h.proy (t.moldes i j)) (h.proy (t.moldes j i))
    (h.finita _) (h.finita _)
  refine vence_mono ?_ d
  rintro _ _ x y ⟨e,q,u,a,k⟩
  obtain ⟨l,r,s⟩ := k i j lt.ne
  obtain ⟨v,w,z⟩ := k j i (Ne.symm lt.ne)
  rw [ite_eq_left lt] at r
  rw [ite_eq_right (not_lt_of_ge lt.le)] at w
  exact ⟨l,r,v,w,e,q,u,a,s,z⟩

theorem Tipo.triangulo {t : Tipo L n} (h : Instancia L n μ p F)
    (s : ∀ {x y}, G x y → G y x) (d : Duelo (t.objetivo G) p p) :
    ∃ x y z, G x y ∧ G x z ∧ G y z :=
  por_guia s t.codigo.val (t.dupla F) (t.acopla h)
    (Tipo.pareja h d (i:=0) (j:=1) (by decide))
    (Tipo.pareja h d (i:=0) (j:=2) (by decide))
    (Tipo.pareja h d (i:=1) (j:=2) (by decide))

theorem CubreFormas.triangulo (h : CubreFormas L n) (u : Instancia L n μ p F)
    (c : Cuenta p hojas) (s : ∀ {x y}, G x y → G y x)
    (e : Duelo (color G) (Aux.olvida p) (Aux.olvida p)) :
    ∃ x y z, G x y ∧ G x z ∧ G y z := by
  have q : Duelo (fun l r x y => ∃ t : Tipo L n, t.objetivo G l r x y) p p := by
    refine convertir ?_ (registrar p p e)
    intro x y m k _ _ hx hy ca az
    obtain ⟨g,t⟩ := h x.2 y.2 (by rw [c x m hx,c y k hy];exact ca)
    exact ⟨g,az,t⟩
  obtain ⟨t,d⟩ := fijar_tipo (G:=fun t : Tipo L n => t.objetivo G) p p q
  exact Tipo.triangulo u s d

theorem CubreFormas.sin_plan (h : CubreFormas L n) {a b c : Ord}
    (x : Modelos.Operacion a) (y : Modelos.Operacion b) (z : Modelos.Operacion c) :
    SinPlan (capa3 x y z n) (fisica x y z n) := by
  intro G s tri e
  rw [← borrar3] at e
  obtain ⟨F,g⟩ := compilar3 x y z L n
  obtain ⟨v,w,u,l,r,t⟩ := h.triangulo g (contar3 x y z n) s e
  exact tri _ _ _ l r t

theorem CubreFormas.particion (h : CubreFormas L n) {a b c : Ord}
    (x : Modelos.Operacion a) (y : Modelos.Operacion b) (z : Modelos.Operacion c)
    (num : (a+b+c).card ≤ ℵ₀) :
    Modelos.Particion (ω^(ω^(a+b+c))) :=
  basta_sin_plan x y z num (h.sin_plan x y z)

end Particion592.Interaccion
#print Particion592.Interaccion.CubreFormas
#check Particion592.Interaccion.CubreFormas.particion
#print axioms Particion592.Interaccion.CubreFormas.particion
