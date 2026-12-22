export const meta = {
  name: 'dream-arena',
  description: 'Fresh subagents solve fixed Dream tasks with only the dream binary, five at a time',
  phases: [{ title: 'Solve' }],
}
const { set, ids } = args
const prompt = (id) => `Solve the programming task described in /home/user/arena/runs/${set}-${id}/TASK.txt and leave the solution as main.dream in that same directory.

The language is Dream, a new language you have not seen before. Your only source of information about it is its compiler, /home/user/arena/bin/dream. Begin with \`/home/user/arena/bin/dream help\`.

Rules:
- Work only inside /home/user/arena/runs/${set}-${id} (cd there first, and always call the compiler by the path above from there). Do not read anything else on this machine: no repositories, no notes, no other runs, nothing in /home/user/arena/bin, and do not extract text from the binary. No web access.
- Do the work yourself, without starting other agents.
- Check your program against the examples in the task; it is graded with further hidden inputs.
- Stop when you believe it is right, or give up after 40 compiler calls.
- Reply with one line: "done" or "not done: why".`
const queue = [...ids]
const results = []
phase('Solve')
await parallel(Array.from({ length: 5 }, () => async () => {
  while (queue.length) {
    const id = queue.shift()
    const answer = await agent(prompt(id), { label: `${set}:${id}`, phase: 'Solve', model: 'sonnet' })
    results.push({ id, answer: String(answer).slice(0, 300) })
  }
}))
return results