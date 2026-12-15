import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg34extra : Nat := tomaNumero% "datos/P5-34.extra"
noncomputable def pg34M : Mundo := presenta baseL 34 pg34extra

private noncomputable def pg34G : Grupo := tomaGrupo% "datos/P5-34.serie"
private theorem pg34Gf0 : pg34G.t.bien pg34M.n pg34M.w := by decide +kernel
private theorem pg34Gf1 : buscar pg34M pg34G.b pg34G.mascara pg34G.t.a pg34G.d.a pg34G.a := by decide +kernel
private theorem pg34Gf2 : buscar pg34M pg34G.b pg34G.mascara pg34G.t.b pg34G.d.b pg34G.l := by decide +kernel
private theorem pg34Gf3 : buscar pg34M pg34G.b pg34G.mascara pg34G.t.c pg34G.d.c pg34G.c := by decide +kernel
private theorem pg34Gf4 : enlaza pg34M pg34G.t pg34G.d 1 pg34G.u := by decide +kernel
private theorem pg34Gf5 : enlaza pg34M pg34G.t pg34G.d 2 pg34G.v := by decide +kernel
private theorem pg34Gf6 : enlaza pg34M pg34G.t pg34G.d 3 pg34G.w := by decide +kernel
private theorem reglaspg34G : Reglas pg34M pg34G :=
  ⟨pg34Gf0,pg34Gf1,pg34Gf2,pg34Gf3,pg34Gf4,pg34Gf5,pg34Gf6⟩

private noncomputable def pg34F : Placa := tomaPlaca% "datos/P5-34.placa"
private theorem pg34Ff0 : pg34F.normal := by decide +kernel
private theorem pg34Ff1 : sinLetras pg34F.n pg34F.nodos := by decide +kernel
private theorem pg34Ff2 : pg34F.giros := by decide +kernel
private theorem pg34Ff3 : seguidas pg34F.m pg34F.nodos pg34F.cola pg34F.reforzar := by decide +kernel
private theorem pg34Ff4 : presenteEn pg34F.n pg34F.nodos pg34F.pago pg34F.acierto := by decide +kernel
private theorem pg34Ff5 : presenteEn pg34F.n pg34F.nodos pg34F.falta pg34F.fallo := by decide +kernel
private theorem pg34Ff6 : buscar pg34M pg34G.b pg34G.mascara pg34F.idiomas pg34F.destinos pg34F.busqueda := by decide +kernel
private theorem pg34Ff7 : saltos pg34M pg34F.n pg34F.nodos pg34F.falta pg34F.idiomas pg34F.destinos := by decide +kernel
private theorem pg34Ff8 : bordes pg34M.n pg34F.n pg34G.t pg34F.nodos pg34F.pago pg34F.cola := by decide +kernel
private theorem pg34Ff9 : pg34F.publica := by decide +kernel
private theorem listapg34F : Lista pg34M pg34G pg34F :=
  ⟨pg34Ff0,pg34Ff1,pg34Ff2,pg34Ff3,pg34Ff4,pg34Ff5,pg34Ff6,pg34Ff7,pg34Ff8,pg34Ff9⟩

private noncomputable def pg34T : TablaProducto := tomaProducto% "datos/P5-34.prod"
private theorem pg34Tf0 : pg34M.w=28 := by decide +kernel
private theorem pg34Tf1 : acaba pg34M.n pg34T.t := by decide +kernel
private theorem pg34Tf2 : registro pg34M.m pg34T.inicio.cant pg34T.t pg34T.inicio.datos := by decide +kernel
private theorem pg34Tf3 : indica pg34M.m pg34T.lista pg34T.inicio.control := by decide +kernel
private theorem pg34Tf4 : carga pg34M.m pg34T.lista pg34T.t pg34T.v pg34T.completar := by decide +kernel
private theorem pg34Tf5 : buscar pg34M pg34T.b pg34T.mascara pg34T.t.a pg34T.d.x pg34T.da := by decide +kernel
private theorem pg34Tf6 : buscar pg34M pg34T.b pg34T.mascara pg34T.t.b pg34T.d.y pg34T.db := by decide +kernel
private theorem pg34Tf7 : enLetra pg34M pg34T.t pg34T.d 1 pg34T.uno := by decide +kernel
private theorem pg34Tf8 : enLetra pg34M pg34T.t pg34T.d 2 pg34T.dos := by decide +kernel
private theorem pg34Tf9 : enLetra pg34M pg34T.t pg34T.d 3 pg34T.tres := by decide +kernel
private theorem pg34Tf10 : porTres pg34M pg34T.t pg34T.v pg34T.d pg34T.separador := by decide +kernel
private theorem prodpg34T : Probada pg34M pg34T :=
  ⟨pg34Tf0,pg34Tf1,pg34Tf2,pg34Tf3,pg34Tf4,pg34Tf5,pg34Tf6,pg34Tf7,pg34Tf8,pg34Tf9,pg34Tf10⟩

private noncomputable def pg34Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-34-0.ped"
private theorem okpg34Y0 : pg34Y0.todas
    (Testigo.ver columnas pg34F.carta pg34T.inicio sinGiros) := by decide +kernel

private noncomputable def pg34Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-34-1.ped"
private theorem okpg34Y1 : pg34Y1.todas
    (Testigo.ver columnas pg34F.carta pg34T.inicio sinGiros) := by decide +kernel

private noncomputable def pg34Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-34-2.ped"
private theorem okpg34Y2 : pg34Y2.todas
    (Testigo.ver columnas pg34F.carta pg34T.inicio sinGiros) := by decide +kernel

private noncomputable def pg34Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-34-3.ped"
private theorem okpg34Y3 : pg34Y3.todas
    (Testigo.ver columnas pg34F.carta pg34T.inicio sinGiros) := by decide +kernel

private noncomputable def pg34Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-34-4.ped"
private theorem okpg34Y4 : pg34Y4.todas
    (Testigo.ver columnas pg34F.carta pg34T.inicio sinGiros) := by decide +kernel

noncomputable def pg34Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg34Y0) (bancoP pg34Y1)) (Coleccion.rama (bancoP pg34Y2) (Coleccion.rama (bancoP pg34Y3) (bancoP pg34Y4))))

theorem pg34Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg34M A 34) :
    Acredita (Excepcion A columnas) pg34Banco := by
  have a := listapg34F.menu reglaspg34G (M:=A) h
  have u := prodpg34T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg34Y0) (aceptaP z a u (no_gira _) okpg34Y1)) (acreditar (aceptaP z a u (no_gira _) okpg34Y2) (acreditar (aceptaP z a u (no_gira _) okpg34Y3) (aceptaP z a u (no_gira _) okpg34Y4))))

#print axioms pg34Verificado

end Particion592.Nucleo.Caso5
