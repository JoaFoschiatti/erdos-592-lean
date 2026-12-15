import ElegirBloque

/-!
# Coordinar dos elecciones de bloque

La coordenada del bloque coincide. Las otras coordenadas pueden
coincidir o ir en un orden prescrito.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

variable {M : Type} {A : Base} {B : ℕ → Base} {I : ℕ → Type} {d : Ord}
    {V : Votos I} {S T : Banda} {i a b : Actor}
    {x y : (j : Σ n, I n) → (B j.1).R}

def Coordina (V : Votos I) (r : ∀ n, I n → I n → Prop) :=
  ∀ U ∈ V.J, ∀ W ∈ V.J, ∀ Z ∈ Modelos.semillas, ∃ n ∈ Z, ∃ m l : I n,
     (⟨n,m⟩ : Σ n, I n) ∈ U ∧ (⟨n,l⟩ : Σ n, I n) ∈ W ∧ r n m l

theorem Coordina.empareja {r : ∀ n, I n → I n → Prop} (v : Coordina V r)
    (sx : ∀ j, (x j).zona=S) (sy : ∀ j, (y j).zona=T)
    (x1 : ∀ j, (x j).valida (B j.1).U) (y1 : ∀ j, (y j).valida (B j.1).U)
    (c : ∀ n m l, r n m l → Afin i a b (B n).U (x ⟨n,m⟩) (y ⟨n,l⟩)) :
    Afin i a b (reunir B).U (unirRama V B S x) (unirRama V B T y) := by
  have ex := valida_suma V sx x1
  have ey := valida_suma V sy y1
  refine ⟨ex.1,ey.1,ex.2,ey.2,?_⟩
  intro W k l h g q
  apply aceptar_dos
  intro u t
  let Z := {n | ∀ᶠ z in (B n).U, Acopla i a b (k (inclusion B n z)) (l (inclusion B n z))}
  have hz : Z ∈ Modelos.semillas := q
  obtain ⟨n,hn,m,f,u1,t1,ok⟩ := v u.val (Ultrafilter.frequently_iff_eventually.mp u.property)
    t.val (Ultrafilter.frequently_iff_eventually.mp t.property) Z hz
  refine ⟨_,u1,_,t1,?_⟩
  have j := (c n m f ok).llevar (inclusion B n)
  rw [sx,sy] at j
  exact j.tocar _ _ h g (Ultrafilter.mem_map.mpr hn)

theorem mismo (V : Votos I) : Coordina V (fun _ m l => m=l) := by
  intro U h W g Z t
  obtain ⟨j,m,l,u⟩ := (Eventually.and h (Eventually.and g (V.transfiere t))).exists
  exact ⟨j.1,u,j.2,j.2,m,l,rfl⟩

def inicial : Votos (fun _ => Unit) where
  J := Modelos.semillas.map (fun n => ⟨n,()⟩)
  marginal := by rw [Ultrafilter.map_map];exact Ultrafilter.map_id _

def Limite (f : ℕ → Ord) (d : Ord) :=
  Order.IsSuccLimit d ∧ (∀ n, f n < d) ∧ ∀ t<d, ∀ᶠ n in Modelos.semillas, t≤f n

theorem sobre_inicial {e : ℕ → Ord} (h : Limite e d) :
    Sube inicial d (fun j => e j.1) :=
  sube_limite h.1 (fun _ => h.2.1 _) (fun t k => inicial.desde (h.2.2 t k))

variable {u : M → ℕ}

def Simple.union {e : ℕ → Ord} (h : Limite e d)
    (p : ∀ n, Simple A (B n) u (e n)) : Simple A (reunir B) u d where
  uno := eleccion inicial B (fun _ => 0) (sube_constante inicial 0)
    (fun j => (p j.1).uno)
  todos := eleccion inicial B (fun j => e j.1) (sobre_inicial h) (fun j => (p j.1).todos)
  paso := by
    intro i a b x y s t f g u1 v1 r
    exact (mismo inicial).empareja (B:=B)
      (x:=fun j => (p j.1).uno.lee x s f) (y:=fun j => (p j.1).uno.lee y t g)
      (fun j => (p j.1).uno.zona _ _ _) (fun j => (p j.1).uno.zona _ _ _)
      (fun j => (p j.1).uno.valida u1 ⟨r.izq,r.trans1⟩ _)
      (fun j => (p j.1).uno.valida v1 ⟨r.der,r.trans2⟩ _)
      (fun n _ _ _ => (p n).paso u1 v1 r)
  unoMuchos := by
    intro i a b x y s t f g u1 v1 r q
    exact (mismo inicial).empareja (B:=B)
      (x:=fun j => (p j.1).todos.lee x s f) (y:=fun j => (p j.1).uno.lee y t g)
      (fun j => (p j.1).todos.zona _ _ _) (fun j => (p j.1).uno.zona _ _ _)
      (fun j => (p j.1).todos.valida u1 ⟨r.izq,r.trans1⟩ _)
      (fun j => (p j.1).uno.valida v1 ⟨r.der,r.trans2⟩ _)
      (fun n _ _ _ => (p n).unoMuchos u1 v1 r q)

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.Simple.union
