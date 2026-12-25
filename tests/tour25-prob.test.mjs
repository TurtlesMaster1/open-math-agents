// The lists of problems (home, /programs/<source>, /physics, /biology, /chemistry, /cs, the map): what a row says of a solved problem, what a
// list does when its answer fails, comes late, or is left and come back to, and accents in the search boxes. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/tour25-prob.test.mjs   (needs npm install)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/content/open_review.json": "export default { confirmed: { yes: {} }, flagged: { wrong: { reason: 'r' } }, known: { old: { reason: 'r' } } };",
  "@/content/community_review.json": "export default {};",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("./") && c.parentURL?.endsWith(".tsx")) return next(new URL(`components/${s.slice(2)}.tsx`, root).href, c);
    if (s.startsWith("@/components/")) return next(new URL(`${s.slice(2)}.tsx`, root).href, c);
    return next(s.startsWith("@/lib/") ? new URL(`${s.slice(2)}.ts`, root).href : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { createElement: h } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { fold } = await import("../lib/fold.ts");
const { rowMarks } = await import("../lib/rowmarks.ts");
const { readKept } = await import("../lib/listkept.ts");
const { rowExcerpt } = await import("../lib/texplain.ts");
const { default: ProblemRow } = await import("../components/ProblemRow.tsx");
const read = (f) => readFileSync(new URL(f, root), "utf8");

const ROW = { id: "p", title: "T", source: "S", kind: "open", fields: ["Algebra"], difficulty: 5, prize: null, excerpt: "E" };
const said = (p) => [...renderToStaticMarkup(h(ProblemRow, { p: { ...ROW, ...p } })).matchAll(/<span class="badge[^"]*"[^>]*>([^<]*)</g)].map((m) => m[1]).filter((x) => x !== "S" && x !== "Algebra");

test("a row never says both that a problem is to be proved and that it has a proof", () => {
  assert.deepEqual(said({}), ["Open: find a proof"]);
  assert.deepEqual(said({ solved: true }), ["Solved"]);
  assert.deepEqual(said({ pending: true }), ["Proof accepted · being verified"]);
  assert.deepEqual(said({ kind: "unformalized" }), ["Open · needs a Lean statement"]);
  assert.deepEqual(said({ kind: "unformalized", solved: true }), ["Solved"]);
  assert.deepEqual(said({ kind: "known", claimed: true }), ["Announced, unverified", "Claimed solved"]);
  assert.deepEqual(said({ kind: "known", claimed: true, solved: true }), ["Known result", "Formalized in Lean"]);
  assert.deepEqual(said({ kind: "known", solved: true }), ["Known result", "Formalized in Lean"]);
  assert.deepEqual(said({ kind: "warmup", solved: true }), ["Warm-up", "Warm-up done"]);
  // plain-word search: its own words for the state stay
  assert.deepEqual(said({ stateText: "Solved here", solved: true }), ["Solved here", "Solved"]);
});

test("the marks of a row: accepted proofs under review are neither solved nor plainly open", () => {
  const solved = new Set(["yes", "wrong", "old", "new", "k"]);
  assert.deepEqual(rowMarks(solved, "open", "yes"), { solved: true, pending: false });
  assert.deepEqual(rowMarks(solved, "open", "new"), { solved: false, pending: true });
  assert.deepEqual(rowMarks(solved, "unformalized", "new"), { solved: false, pending: true });
  assert.deepEqual(rowMarks(solved, "open", "wrong"), { solved: false, pending: false });
  assert.deepEqual(rowMarks(solved, "known", "k"), { solved: true, pending: false });
  assert.deepEqual(rowMarks(solved, "open", "none"), { solved: false, pending: false });
  // the first rows of a page and those of the API are marked by the same function
  for (const f of ["app/page.tsx", "app/programs/[source]/page.tsx", "app/api/problems/route.ts"]) assert.match(read(f), /\.\.\.rowMarks\(/, f);
});

test("/programs/<source>: open problems solved are the confirmed ones", () => {
  const src = read("app/programs/[source]/page.tsx");
  assert.match(src, /openSolved = ps\.filter\(\(p\) => solvedSet\.has\(p\.id\) && outcomeOf\(p\.kind, p\.id\) === "open"\)/);
  assert.match(src, /"solved here \(\{open\} open\)", \{ open: openSolved \}/);
  assert.doesNotMatch(src, /className="n">\{(?:ps\.length|t\.left|solvedHere)/);
});

test("accents and capitals do not matter in the list search boxes", () => {
  assert.equal(fold("Hückel RÉNYI Erdős"), "huckel renyi erdos");
  assert.equal(fold("ascii Text 1/2"), "ascii text 1/2");
  assert.equal(fold("ℝⁿ over ℚ"), "rn over q");
  for (const f of ["PhysicsList", "BiologyList", "CsList", "MapCanvas"]) {
    const s = read(`components/${f}.tsx`);
    assert.match(s, /import \{ fold \} from "@\/lib\/fold"/, f);
    assert.doesNotMatch(s, /(?:q|query|title)[^\n;]*\.toLowerCase\(\)\.(?:split|includes)/, f);
  }
});

test("the list kept in the browser's history: read only when it is whole", () => {
  const k = { q: "", kind: "all", source: "OEIS", field: "all", sort: "hardest", status: "only", rows: 90 };
  assert.deepEqual(readKept({ other: 1, problemList: k }), k);
  assert.equal(readKept({ problemList: { ...k, rows: 5000 } }).rows, 200);
  assert.equal(readKept({ problemList: { ...k, rows: 0 } }).rows, 30);
  for (const bad of [null, undefined, {}, { problemList: 3 }, { problemList: { ...k, kind: 4 } }, { problemList: { ...k, rows: "90" } }]) assert.equal(readKept(bad), null);
});

test("excerpts: a Markdown link is its words", () => {
  assert.equal(rowExcerpt("See [OEIS A105020](https://oeis.org/A105020), a(n)."), "See OEIS A105020, a(n).");
  assert.equal(rowExcerpt("A [ring](https://en.wikipedia.org/wiki/Ring_(mathematics)) R."), "A ring R.");
  assert.equal(rowExcerpt("On [0,1](x) and [a](b)."), "On [0,1](x) and [a](b).");
  assert.equal(rowExcerpt("Let x be as in [this list](https://oeis.org/A1", 46), "Let x be as in this list…");
});
