import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg22extra : Nat := tomaNumero% "datos/P8-22.extra"
noncomputable def pg22M : Mundo := presenta baseL 22 pg22extra

private noncomputable def pg22G : Grupo := tomaGrupo% "datos/P8-22.serie"
private theorem pg22Gf0 : pg22G.t.bien pg22M.n pg22M.w := by decide +kernel
private theorem pg22Gf1 : buscar pg22M pg22G.b pg22G.mascara pg22G.t.a pg22G.d.a pg22G.a := by decide +kernel
private theorem pg22Gf2 : buscar pg22M pg22G.b pg22G.mascara pg22G.t.b pg22G.d.b pg22G.l := by decide +kernel
private theorem pg22Gf3 : buscar pg22M pg22G.b pg22G.mascara pg22G.t.c pg22G.d.c pg22G.c := by decide +kernel
private theorem pg22Gf4 : enlaza pg22M pg22G.t pg22G.d 1 pg22G.u := by decide +kernel
private theorem pg22Gf5 : enlaza pg22M pg22G.t pg22G.d 2 pg22G.v := by decide +kernel
private theorem pg22Gf6 : enlaza pg22M pg22G.t pg22G.d 3 pg22G.w := by decide +kernel
private theorem reglaspg22G : Reglas pg22M pg22G :=
  ⟨pg22Gf0,pg22Gf1,pg22Gf2,pg22Gf3,pg22Gf4,pg22Gf5,pg22Gf6⟩

private noncomputable def pg22F : Placa := tomaPlaca% "datos/P8-22.placa"
private theorem pg22Ff0 : pg22F.normal := by decide +kernel
private theorem pg22Ff1 : sinLetras pg22F.n pg22F.nodos := by decide +kernel
private theorem pg22Ff2 : pg22F.giros := by decide +kernel
private theorem pg22Ff3 : seguidas pg22F.m pg22F.nodos pg22F.cola pg22F.reforzar := by decide +kernel
private theorem pg22Ff4 : presenteEn pg22F.n pg22F.nodos pg22F.pago pg22F.acierto := by decide +kernel
private theorem pg22Ff5 : presenteEn pg22F.n pg22F.nodos pg22F.falta pg22F.fallo := by decide +kernel
private theorem pg22Ff6 : buscar pg22M pg22G.b pg22G.mascara pg22F.idiomas pg22F.destinos pg22F.busqueda := by decide +kernel
private theorem pg22Ff7 : saltos pg22M pg22F.n pg22F.nodos pg22F.falta pg22F.idiomas pg22F.destinos := by decide +kernel
private theorem pg22Ff8 : bordes pg22M.n pg22F.n pg22G.t pg22F.nodos pg22F.pago pg22F.cola := by decide +kernel
private theorem pg22Ff9 : pg22F.publica := by decide +kernel
private theorem listapg22F : Lista pg22M pg22G pg22F :=
  ⟨pg22Ff0,pg22Ff1,pg22Ff2,pg22Ff3,pg22Ff4,pg22Ff5,pg22Ff6,pg22Ff7,pg22Ff8,pg22Ff9⟩

private noncomputable def pg22T : TablaProducto := tomaProducto% "datos/P8-22.prod"
private theorem pg22Tf0 : pg22M.w=28 := by decide +kernel
private theorem pg22Tf1 : acaba pg22M.n pg22T.t := by decide +kernel
private theorem pg22Tf2 : registro pg22M.m pg22T.inicio.cant pg22T.t pg22T.inicio.datos := by decide +kernel
private theorem pg22Tf3 : indica pg22M.m pg22T.lista pg22T.inicio.control := by decide +kernel
private theorem pg22Tf4 : carga pg22M.m pg22T.lista pg22T.t pg22T.v pg22T.completar := by decide +kernel
private theorem pg22Tf5 : buscar pg22M pg22T.b pg22T.mascara pg22T.t.a pg22T.d.x pg22T.da := by decide +kernel
private theorem pg22Tf6 : buscar pg22M pg22T.b pg22T.mascara pg22T.t.b pg22T.d.y pg22T.db := by decide +kernel
private theorem pg22Tf7 : enLetra pg22M pg22T.t pg22T.d 1 pg22T.uno := by decide +kernel
private theorem pg22Tf8 : enLetra pg22M pg22T.t pg22T.d 2 pg22T.dos := by decide +kernel
private theorem pg22Tf9 : enLetra pg22M pg22T.t pg22T.d 3 pg22T.tres := by decide +kernel
private theorem pg22Tf10 : porTres pg22M pg22T.t pg22T.v pg22T.d pg22T.separador := by decide +kernel
private theorem prodpg22T : Probada pg22M pg22T :=
  ⟨pg22Tf0,pg22Tf1,pg22Tf2,pg22Tf3,pg22Tf4,pg22Tf5,pg22Tf6,pg22Tf7,pg22Tf8,pg22Tf9,pg22Tf10⟩

private noncomputable def pg22Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-22-0.ped"
private theorem okpg22Y0 : pg22Y0.todas
    (Testigo.ver columnas pg22F.carta pg22T.inicio sinGiros) := by decide +kernel

private noncomputable def pg22Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-22-1.ped"
private theorem okpg22Y1 : pg22Y1.todas
    (Testigo.ver columnas pg22F.carta pg22T.inicio sinGiros) := by decide +kernel

private noncomputable def pg22Y2 : Coleccion Testigo := tomaTestigos% "datos/P8-22-2.ped"
private theorem okpg22Y2 : pg22Y2.todas
    (Testigo.ver columnas pg22F.carta pg22T.inicio sinGiros) := by decide +kernel

private noncomputable def pg22Y3 : Coleccion Testigo := tomaTestigos% "datos/P8-22-3.ped"
private theorem okpg22Y3 : pg22Y3.todas
    (Testigo.ver columnas pg22F.carta pg22T.inicio sinGiros) := by decide +kernel

private noncomputable def pg22Y4 : Coleccion Testigo := tomaTestigos% "datos/P8-22-4.ped"
private theorem okpg22Y4 : pg22Y4.todas
    (Testigo.ver columnas pg22F.carta pg22T.inicio sinGiros) := by decide +kernel

noncomputable def pg22Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg22Y0) (bancoP pg22Y1)) (Coleccion.rama (bancoP pg22Y2) (Coleccion.rama (bancoP pg22Y3) (bancoP pg22Y4))))

theorem pg22Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg22M A 22) :
    Acredita (Excepcion A columnas) pg22Banco := by
  have a := listapg22F.menu reglaspg22G (M:=A) h
  have u := prodpg22T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg22Y0) (aceptaP z a u (no_gira _) okpg22Y1)) (acreditar (aceptaP z a u (no_gira _) okpg22Y2) (acreditar (aceptaP z a u (no_gira _) okpg22Y3) (aceptaP z a u (no_gira _) okpg22Y4))))

#print axioms pg22Verificado

end Particion592.Nucleo.Caso8
