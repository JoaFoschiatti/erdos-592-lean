import Subpedidos
import Frentes

/-!
# El primer hijo que sobrevivió a la eliminación de marcas

La condición sobre un conjunto A comienza antes de conocer ese primer
hijo. Cada hijo que se omite transporta A al estado siguiente. Cuando
finalmente se elige uno, conserva A tanto para la entrada como para la
continuación. El nuevo presupuesto es estrictamente menor que el inicial.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones

def Agrega {M : Type} (R : Adorno M) (S : Adorno (List M)) : Adorno (List M)
  | [],_ => False
  | m::t,l => ∃ u, R m u ∧ ∃ v, S t v ∧ l=u++v

inductive Repite {M : Type} (R : Adorno M) (S : Adorno (List M)) : Adorno (List M) where
  | fin {t l} : S t l → Repite R S t l
  | paso {m u t v} : R m u → Repite R S t v → Repite R S (m::t) (u++v)

theorem Repite.separa {M : Type} {R : Adorno M} {S : Adorno (List M)}
    {t l} (a : Repite R S t l) : S t l ∨ Agrega R (Repite R S) t l := by
  cases a with
  | fin h => exact .inl h
  | paso h g => exact .inr ⟨_,h,_,g,rfl⟩

variable {Q A B M : Type} {μ : Ultrafilter A} {T : Arbol Q A}
  {p : Aux A (Option M)} {q : A → Aux B (List M)}
  {C : Cierre T B} {r : Ord} {n : ℕ} {x : Estado T μ n}
  {W : Type 1} {E : Entorno W} {w : W} {K : B → Lista → W → Prop}
  {R : Adorno M} {S : Adorno (List M)}

def retiene (p : Aux A (Option M)) (q : A → Aux B (List M)) (E : Entorno W)
    (R : Adorno M) (S : Adorno (List M)) (K : B → Lista → W → Prop) (w : W) :=
  Interpreta p E (Presente R) (fun v l t => Interpreta (q v) E S
    (fun b u => K b (l++u)) t) w

theorem caso_hijo (no : Proyecta p (Fijo none) (mudo μ)) (d : Pocos R)
    (h : Interpreta (Aux.unir p q (fun _ v => v) saltar) E (Agrega R S) K w) :
    (∀ᶠ v in μ, Interpreta (q v) E (Agrega R S) K w) ∨ retiene p q E R S K w := by
  let L := fun (v : A × Option M) (_ : Lista) (t : W) =>
    ∃ l, Fijo none v.2 l ∧ Interpreta (q v.1) E (Agrega R S) K t
  let H := fun (v : A × Option M) (_ : Lista) (t : W) =>
    ∃ l, Presente R v.2 l ∧ Interpreta (q v.1) E S (fun b u => K b (l++u)) t
  have a : p.eval E L w ∨ p.eval E H w := by
    apply (eval_union _ _ _ _ _).mp
    refine eval_mono ?_ h.unir
    rintro ⟨v,m⟩ _ t g
    cases m with
    | none => exact .inl ⟨[],⟨rfl,rfl⟩,g⟩
    | some m =>
      right
      let _ := d m
      let f := fun (l : {l // R m l}) (b : B × List M) (_ : Lista) (u : W) =>
        ∃ r, S b.2 r ∧ K b.1 (l.val++r) u
      have z : (q v).eval E (fun b l u => ∃ i, f i b l u) t := by
        refine eval_mono ?_ g
        rintro b _ u ⟨l,⟨l₁,h₁,r,h₂,rfl⟩,k⟩
        exact ⟨⟨l₁,h₁⟩,r,h₂,k⟩
      obtain ⟨i,y⟩ := (eval_finito (q v) _ _ _).mp z
      exact ⟨i.val,⟨m,rfl,i.property⟩,y⟩
  exact a.imp_left (fun l => eval_mudo.mp (no E (fun v _ t => Interpreta (q v) E
    (Agrega R S) K t) _ l))

theorem primero_aceptado (no : Proyecta p (Fijo none) (mudo μ)) (d : Pocos R)
    (act : fondo x r) (h : Interpreta (Aux.cadena C p r x) E (Agrega R S) K w)
    {P : Set (X T μ n)} (largo : P ∈ x) :
    ∃ t < r, ∃ y : X T μ (n+1), proy y ∈ P ∧ cuida y ((n:Ord)+1+t) P ∧
      retiene p (fun v => Aux.cadena C p t (hijo y v)) E R S K w := by
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rcases eq_or_ne r 0 with z|z
    · subst r
      rw [Interpreta,Aux.cadena,ite_eq_left rfl,Aux.blanco,eval] at h
      obtain ⟨_,_,e,_⟩ := h.exists
      contradiction
    rw [Interpreta,Aux.cadena_pos _ _ _ _ (pos_iff_ne_zero.mpr z) act,eval] at h
    obtain ⟨i,h⟩ := h
    rw [eval] at h
    have b := (servicio act (saldo_menor i)).cuida largo
    obtain ⟨y,k,hp,f⟩ := (h.and_eventually b).exists
    rcases caso_hijo no d k with l|l
    · obtain ⟨v,hv,bv,lv⟩ := (l.and f).exists
      obtain ⟨t,g,u,m,a,r⟩ := ih _ (saldo_menor i) bv.2.1 hv lv
      exact ⟨t,g.trans (saldo_menor i),u,m,a,r⟩
    exact ⟨_,saldo_menor i,y,hp,f.mono (fun _ a => ⟨a.1.1,a.1.2.1,a.2,a.1.2.2⟩),l⟩

theorem retiene.proyectar {H : Proceso A} {f : A → Proceso B}
    (t : (Aux.olvida p).transmite μ) (z : Proyecta p (Presente R) H)
    (g : ∀ᶠ v in μ, Proyecta (q v) S (f v)) (h : retiene p q E R S K w) :
    (H.ligar f).eval E K w := by
  rw [eval_ligar]
  apply z
  refine eval_mono ?_ (Aux.agrega_valor t g h)
  rintro v _ t ⟨a,l,r,e⟩
  exact ⟨l,r,a E _ _ e⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.primero_aceptado
#print axioms Particion592.Interaccion.retiene.proyectar
